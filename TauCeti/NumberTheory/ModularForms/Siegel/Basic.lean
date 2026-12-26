/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FunLike
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
public import TauCeti.NumberTheory.ModularForms.Siegel.Slash
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Siegel modular forms

Let `ρ` be a holomorphic weight of degree `g` on a finite-dimensional complex normed space `V`
(`TauCeti.SiegelModularForm.Weight`) and `Γ` a subgroup of `Sp_{2g}(ℝ)`. A **Siegel modular form**
of weight `ρ` on `Γ` is a function `f : H_g → V` on the Siegel upper half space that is

* holomorphic,
* invariant under the slash action of `Γ`: `f ∣_ρ γ = f`, that is,
  `f(γ · Ω) = ρ(C Ω + D) f(Ω)` for `γ ∈ Γ` (`TauCeti.SiegelModularForm.apply_smul`), and
* bounded on every Siegel domain `{Ω : Im Ω ≥ c · 1}`, `c > 0`, after slashing by every element
  of `Sp_{2g}(ℚ)`.

The last condition is the condition at the cusps. For `g ≥ 2` and arithmetic `Γ` it follows from
the other two (Koecher's principle); in genus one it does not, since the `j`-function is
holomorphic and invariant under `SL₂(ℤ)`, and it is kept as a field, as in Mathlib's
`ModularForm`.

The forms of weight `ρ` on `Γ` form a complex vector space `M_ρ(Γ)`
(`TauCeti.SiegelModularForm Γ ρ`). A form on `Γ` is a form on every subgroup of `Γ`
(`TauCeti.SiegelModularForm.restrict`), and slashing by `δ ∈ Sp_{2g}(ℚ)` maps `M_ρ(Γ)` to
`M_ρ(δ⁻¹ Γ δ)` (`TauCeti.SiegelModularForm.slash`); this rests on slashing preserving holomorphy
(`TauCeti.SiegelModularForm.mdifferentiable_slash`). Scalar-valued forms of weights `det^k` and
`det^l` multiply to a form of weight `det^{k+l}` (`TauCeti.SiegelModularForm.mul`), and in degree
two the product of binary forms sends forms of weights `ρ_{k,j}` and `ρ_{k',j'}` to a form of
weight `ρ_{k+k',j+j'}` (`TauCeti.SiegelModularForm.vectorMul`); both are instances of the product
through an equivariant bilinear map (`TauCeti.SiegelModularForm.map₂`). A vector fixed by `ρ` is a
constant form (`TauCeti.SiegelModularForm.const`); in particular `1` is a form of weight `det^0`.

Since `-1 ∈ Sp_{2g}(ℝ)` acts trivially on `H_g` with automorphy factor `-1`, invariance under
`-1` says that every value of a form is fixed by `ρ(-1)`
(`TauCeti.SiegelModularForm.rep_neg_one_apply`). This is the **parity lemma**: if `-1 ∈ Γ` and
`ρ(-1)` fixes no nonzero vector, then `M_ρ(Γ) = 0`
(`TauCeti.SiegelModularForm.eq_zero_of_neg_one_mem`). Since `det^k(-1_g) = (-1)^{kg}`, scalar
forms vanish when `k g` is odd, and since `ρ_{k,j}(-1) = (-1)^j`, vector-valued forms of degree two
vanish when `j` is odd. The hypothesis on `ρ(-1)` cannot be weakened to `ρ(-1) ≠ 1`: in genus one,
the constant `(1, 0)` is a nonzero form of the reducible weight `det^0 ⊕ det^1`, for which
`ρ(-1) = diag(1, -1)`.

## Main definitions

* `TauCeti.SiegelUpperHalfSpace.IsBoundedOnSiegelDomains f`: `f` is bounded on every
  `{Ω : Im Ω ≥ c · 1}`, `c > 0`.
* `TauCeti.SiegelModularForm Γ ρ`: Siegel modular forms of weight `ρ` on `Γ`, a complex vector
  space.
* `TauCeti.SiegelModularForm.restrict`: restriction to a subgroup, as a linear map.
* `TauCeti.SiegelModularForm.slash δ`: the slash by `δ ∈ Sp_{2g}(ℚ)`, from `M_ρ(Γ)` to
  `M_ρ(δ⁻¹ Γ δ)`, as a linear map.
* `TauCeti.SiegelModularForm.map₂`: the product of forms through an equivariant bilinear map.
* `TauCeti.SiegelModularForm.mul`, `TauCeti.SiegelModularForm.one`: the product of scalar-valued
  forms and the constant form `1`.
* `TauCeti.SiegelModularForm.vectorMul`: the product of vector-valued forms of degree two.
* `TauCeti.SiegelModularForm.const`: the constant form with a `ρ`-fixed value.

## Main results

* `TauCeti.SiegelModularForm.apply_smul`: the transformation law `f(γ · Ω) = ρ(C Ω + D) f(Ω)`.
* `TauCeti.SiegelModularForm.eq_zero_of_neg_one_mem`: the parity lemma.
* `TauCeti.SiegelModularForm.scalar_eq_zero_of_odd`,
  `TauCeti.SiegelModularForm.vector_eq_zero_of_odd`: if `-1 ∈ Γ`, scalar forms of weight
  `det^k` vanish for `k g` odd, and forms of weight `ρ_{k,j}` vanish for `j` odd; in particular on
  the Siegel modular group `Γ_g`.

## References

* G. van der Geer, *Siegel modular forms and their applications*, in *The 1-2-3 of modular
  forms*, Springer (2008), §§3–4: the definition, and Corollary 4.2 for the parity lemma.
* H. Klingen, *Introductory lectures on Siegel modular forms*, Cambridge Studies in Advanced
  Mathematics 20, Cambridge University Press (1990), Chapter II.
-/

public section

open Matrix
open scoped Manifold ModularForm

namespace TauCeti

variable {g : ℕ}

/-! ### Boundedness on Siegel domains -/

namespace SiegelUpperHalfSpace

variable {V : Type*} [SeminormedAddCommGroup V]

/-- A function on the Siegel upper half space is **bounded on Siegel domains** if, for every
`c > 0`, it is bounded on `{Ω ∈ H_g : Im Ω ≥ c · 1}`, the points whose imaginary part dominates
`c · 1` in the Loewner order (`TauCeti.SiegelUpperHalfSpace.isBoundedOnSiegelDomains_iff`). -/
def IsBoundedOnSiegelDomains (f : SiegelUpperHalfSpace g → V) : Prop :=
  ∀ c : ℝ, 0 < c → Filter.BoundedAtFilter (Filter.principal {Ω : SiegelUpperHalfSpace g |
    ((Ω : Matrix (Fin g) (Fin g) ℂ).map Complex.im - c • 1).PosSemidef}) f

/-- A function is bounded on Siegel domains if and only if, for every `c > 0`, its norm is
bounded on `{Ω ∈ H_g : Im Ω ≥ c · 1}`. -/
theorem isBoundedOnSiegelDomains_iff {f : SiegelUpperHalfSpace g → V} :
    IsBoundedOnSiegelDomains f ↔ ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ Ω : SiegelUpperHalfSpace g,
      ((Ω : Matrix (Fin g) (Fin g) ℂ).map Complex.im - c • 1).PosSemidef → ‖f Ω‖ ≤ C := by
  simp [IsBoundedOnSiegelDomains, Filter.BoundedAtFilter, Asymptotics.isBigO_principal]

/-- Constant functions are bounded on Siegel domains. -/
theorem isBoundedOnSiegelDomains_const (v : V) :
    IsBoundedOnSiegelDomains fun _ : SiegelUpperHalfSpace g ↦ v :=
  fun _ _ ↦ Filter.const_boundedAtFilter _ v

/-- The zero function is bounded on Siegel domains. -/
theorem isBoundedOnSiegelDomains_zero :
    IsBoundedOnSiegelDomains (0 : SiegelUpperHalfSpace g → V) :=
  isBoundedOnSiegelDomains_const 0

variable {f h : SiegelUpperHalfSpace g → V}

/-- A sum of functions bounded on Siegel domains is bounded on Siegel domains. -/
theorem IsBoundedOnSiegelDomains.add (hf : IsBoundedOnSiegelDomains f)
    (hh : IsBoundedOnSiegelDomains h) : IsBoundedOnSiegelDomains (f + h) :=
  fun c hc ↦ (hf c hc).add (hh c hc)

/-- The negative of a function bounded on Siegel domains is bounded on Siegel domains. -/
theorem IsBoundedOnSiegelDomains.neg (hf : IsBoundedOnSiegelDomains f) :
    IsBoundedOnSiegelDomains (-f) :=
  fun c hc ↦ (hf c hc).neg

/-- A difference of functions bounded on Siegel domains is bounded on Siegel domains. -/
theorem IsBoundedOnSiegelDomains.sub (hf : IsBoundedOnSiegelDomains f)
    (hh : IsBoundedOnSiegelDomains h) : IsBoundedOnSiegelDomains (f - h) := by
  simpa only [sub_eq_add_neg] using hf.add hh.neg

/-- A scalar multiple of a function bounded on Siegel domains is bounded on Siegel domains. -/
theorem IsBoundedOnSiegelDomains.const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 V]
    [IsBoundedSMul 𝕜 V] (hf : IsBoundedOnSiegelDomains f) (a : 𝕜) :
    IsBoundedOnSiegelDomains (a • f) :=
  fun c hc ↦ (hf c hc).smul a

/-- The image of functions bounded on Siegel domains under a continuous bilinear map is bounded on
Siegel domains. -/
theorem IsBoundedOnSiegelDomains.clm_apply₂ {𝕜 W U : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 V] [SeminormedAddCommGroup W] [NormedSpace 𝕜 W] [SeminormedAddCommGroup U]
    [NormedSpace 𝕜 U] {h : SiegelUpperHalfSpace g → W} (hf : IsBoundedOnSiegelDomains f)
    (B : V →L[𝕜] W →L[𝕜] U) (hh : IsBoundedOnSiegelDomains h) :
    IsBoundedOnSiegelDomains fun Ω ↦ B (f Ω) (h Ω) := fun c hc ↦
  B.isBoundedBilinearMap.isBigO_comp.trans
    (((hf c hc).norm_left.mul (hh c hc).norm_left).congr_right fun _ ↦ mul_one 1)

end SiegelUpperHalfSpace

open SiegelUpperHalfSpace SiegelModularForm

/-! ### Siegel modular forms -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- A **Siegel modular form** of weight `ρ` on a subgroup `Γ` of `Sp_{2g}(ℝ)`: a holomorphic
function `f : H_g → V` with `f ∣_ρ γ = f` for every `γ ∈ Γ`, such that `f ∣_ρ δ` is bounded on
every Siegel domain `{Ω : Im Ω ≥ c · 1}`, `c > 0`, for every `δ ∈ Sp_{2g}(ℚ)`. The theory is that of
arithmetic subgroups `Γ`, such as the Siegel modular group `Γ_g` and its congruence subgroups. -/
structure SiegelModularForm (Γ : Subgroup (GLSymplectic (Fin g) ℝ)) (ρ : Weight (Fin g) V) where
  /-- The underlying function on the Siegel upper half space. -/
  toFun : SiegelUpperHalfSpace g → V
  mdifferentiable' : MDifferentiable 𝓘(ℂ, Coordinates g) 𝓘(ℂ, V) toFun
  slash_eq_self' : ∀ γ ∈ Γ, toFun ∣[ρ.rep] γ = toFun
  isBoundedOnSiegelDomains_slash' : ∀ δ : GLSymplectic (Fin g) ℚ,
    IsBoundedOnSiegelDomains (toFun ∣[ρ.rep] GLSymplectic.map (Fin g) (Rat.castHom ℝ) δ)

namespace SiegelModularForm

variable {Γ Γ' : Subgroup (GLSymplectic (Fin g) ℝ)} {ρ : Weight (Fin g) V}

instance : FunLike (SiegelModularForm Γ ρ) (SiegelUpperHalfSpace g) V where
  coe := toFun
  coe_injective f h hfh := by cases f; cases h; congr

/-- The underlying function of a form built from its fields. -/
@[simp]
theorem coe_mk (f : SiegelUpperHalfSpace g → V) (hf hΓ hb) :
    ⇑(⟨f, hf, hΓ, hb⟩ : SiegelModularForm Γ ρ) = f :=
  (rfl)

/-- The `toFun` field is the coercion to a function. -/
@[simp]
theorem toFun_eq_coe (f : SiegelModularForm Γ ρ) : f.toFun = ⇑f :=
  (rfl)

/-- Two forms are equal when their values agree at every point. -/
@[ext]
theorem ext {f h : SiegelModularForm Γ ρ} (hfh : ∀ Ω, f Ω = h Ω) : f = h :=
  DFunLike.ext f h hfh

/-- A Siegel modular form is holomorphic. -/
theorem mdifferentiable (f : SiegelModularForm Γ ρ) :
    MDifferentiable 𝓘(ℂ, Coordinates g) 𝓘(ℂ, V) f :=
  f.mdifferentiable'

/-- A Siegel modular form on `Γ` is invariant under the slash action of `Γ`. -/
@[simp]
theorem slash_eq_self (f : SiegelModularForm Γ ρ) {γ : GLSymplectic (Fin g) ℝ} (hγ : γ ∈ Γ) :
    ⇑f ∣[ρ.rep] γ = f :=
  f.slash_eq_self' γ hγ

/-- The slash of a Siegel modular form by an element of `Sp_{2g}(ℚ)` is bounded on Siegel
domains. -/
theorem isBoundedOnSiegelDomains_slash (f : SiegelModularForm Γ ρ)
    (δ : GLSymplectic (Fin g) ℚ) :
    IsBoundedOnSiegelDomains (⇑f ∣[ρ.rep] GLSymplectic.map (Fin g) (Rat.castHom ℝ) δ) :=
  f.isBoundedOnSiegelDomains_slash' δ

/-- A Siegel modular form is bounded on Siegel domains. -/
theorem isBoundedOnSiegelDomains (f : SiegelModularForm Γ ρ) : IsBoundedOnSiegelDomains f := by
  simpa using f.isBoundedOnSiegelDomains_slash 1

/-- **The transformation law**: `f(γ · Ω) = ρ(C Ω + D) f(Ω)` for `γ ∈ Γ`. -/
theorem apply_smul (f : SiegelModularForm Γ ρ) {γ : GLSymplectic (Fin g) ℝ} (hγ : γ ∈ Γ)
    (Ω : SiegelUpperHalfSpace g) :
    f (γ • Ω) =
      ρ.rep (autFactor (Subgroup.inclusion (GSpPos.GLSymplectic_le_GSpPos (Fin g) ℝ) γ) Ω)
        (f Ω) := by
  conv_rhs => rw [← f.slash_eq_self hγ, GLSymplectic_slash_apply, Representation.self_inv_apply]

/-! ### The vector space structure -/

instance : Zero (SiegelModularForm Γ ρ) :=
  ⟨{ toFun := 0
     mdifferentiable' := mdifferentiable_const
     slash_eq_self' := fun _ _ ↦ SlashAction.zero_slash _ _
     isBoundedOnSiegelDomains_slash' := fun _ ↦ by
       rw [SlashAction.zero_slash]
       exact isBoundedOnSiegelDomains_zero }⟩

instance : IsZeroApply (SiegelModularForm Γ ρ) where

instance : Add (SiegelModularForm Γ ρ) where
  add f h :=
    { toFun := f + h
      mdifferentiable' := f.mdifferentiable.add h.mdifferentiable
      slash_eq_self' := fun _ hγ ↦ by rw [SlashAction.add_slash, f.slash_eq_self hγ,
        h.slash_eq_self hγ]
      isBoundedOnSiegelDomains_slash' := fun δ ↦ by
        rw [SlashAction.add_slash]
        exact (f.isBoundedOnSiegelDomains_slash δ).add (h.isBoundedOnSiegelDomains_slash δ) }

instance : IsAddApply (SiegelModularForm Γ ρ) where

instance {α : Type*} [SMul α ℂ] [SMul α V] [IsScalarTower α ℂ V] :
    SMul α (SiegelModularForm Γ ρ) where
  smul a f :=
    { toFun := a • ⇑f
      mdifferentiable' := by
        rw [← smul_one_smul ℂ a ⇑f]
        exact f.mdifferentiable.const_smul _
      slash_eq_self' := fun _ hγ ↦ by
        rw [← smul_one_smul ℂ a ⇑f, GLSymplectic_smul_slash, f.slash_eq_self hγ]
      isBoundedOnSiegelDomains_slash' := fun δ ↦ by
        rw [← smul_one_smul ℂ a ⇑f, GLSymplectic_smul_slash]
        exact (f.isBoundedOnSiegelDomains_slash δ).const_smul _ }

instance {α : Type*} [SMul α ℂ] [SMul α V] [IsScalarTower α ℂ V] :
    IsSMulApply α (SiegelModularForm Γ ρ) where

instance : Neg (SiegelModularForm Γ ρ) where
  neg f :=
    { toFun := -f
      mdifferentiable' := f.mdifferentiable.neg
      slash_eq_self' := fun _ hγ ↦ by rw [SlashAction.neg_slash, f.slash_eq_self hγ]
      isBoundedOnSiegelDomains_slash' := fun δ ↦ by
        rw [SlashAction.neg_slash]
        exact (f.isBoundedOnSiegelDomains_slash δ).neg }

instance : IsNegApply (SiegelModularForm Γ ρ) where

instance : Sub (SiegelModularForm Γ ρ) where
  sub f h :=
    { toFun := f - h
      mdifferentiable' := f.mdifferentiable.sub h.mdifferentiable
      slash_eq_self' := fun _ hγ ↦ by rw [SlashAction.sub_slash, f.slash_eq_self hγ,
        h.slash_eq_self hγ]
      isBoundedOnSiegelDomains_slash' := fun δ ↦ by
        rw [SlashAction.sub_slash]
        exact (f.isBoundedOnSiegelDomains_slash δ).sub (h.isBoundedOnSiegelDomains_slash δ) }

instance : IsSubApply (SiegelModularForm Γ ρ) where

instance : AddCommGroup (SiegelModularForm Γ ρ) := fast_instance% FunLike.addCommGroup

instance : Module ℂ (SiegelModularForm Γ ρ) := fast_instance% FunLike.module

/-! ### Restriction to a subgroup -/

/-- **Restriction to a subgroup**: a form of weight `ρ` on `Γ` is a form on every subgroup
`Γ' ≤ Γ`. -/
def restrict (hΓ : Γ' ≤ Γ) : SiegelModularForm Γ ρ →ₗ[ℂ] SiegelModularForm Γ' ρ where
  toFun f :=
    { toFun := f
      mdifferentiable' := f.mdifferentiable
      slash_eq_self' := fun _ hγ ↦ f.slash_eq_self (hΓ hγ)
      isBoundedOnSiegelDomains_slash' := f.isBoundedOnSiegelDomains_slash }
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)

/-- Restriction does not change the underlying function. -/
@[simp]
theorem coe_restrict (hΓ : Γ' ≤ Γ) (f : SiegelModularForm Γ ρ) : ⇑(restrict hΓ f) = f :=
  (rfl)

/-- Restriction is injective. -/
theorem restrict_injective (hΓ : Γ' ≤ Γ) : Function.Injective (restrict (ρ := ρ) hΓ) :=
  fun _ _ hfh ↦ ext fun Ω ↦ congr($hfh Ω)

/-! ### Slashing by rational symplectic matrices -/

/-- **Slashing by `δ ∈ Sp_{2g}(ℚ)`** maps forms of weight `ρ` on `Γ` to forms of weight `ρ` on the
conjugate `δ⁻¹ Γ δ`. The slashed function is holomorphic since `ρ` is
(`TauCeti.SiegelModularForm.mdifferentiable_slash`), and its slashes by `Sp_{2g}(ℚ)` are slashes
of `f` by `Sp_{2g}(ℚ)`. -/
noncomputable def slash (δ : GLSymplectic (Fin g) ℚ) :
    SiegelModularForm Γ ρ →ₗ[ℂ] SiegelModularForm
      (Γ.map (MulAut.conj (GLSymplectic.map (Fin g) (Rat.castHom ℝ) δ)⁻¹ :
        GLSymplectic (Fin g) ℝ →* GLSymplectic (Fin g) ℝ)) ρ where
  toFun f :=
    { toFun := ⇑f ∣[ρ.rep] GLSymplectic.map (Fin g) (Rat.castHom ℝ) δ
      mdifferentiable' := GLSymplectic_mdifferentiable_slash ρ _ f.mdifferentiable
      slash_eq_self' := fun γ hγ ↦ by
        obtain ⟨η, hη, rfl⟩ := Subgroup.mem_map.1 hγ
        simp only [MonoidHom.coe_ofClass, MulAut.conj_apply, inv_inv]
        rw [← SlashAction.slash_mul, show ∀ δ' : GLSymplectic (Fin g) ℝ,
          δ' * (δ'⁻¹ * η * δ') = η * δ' from fun _ ↦ by group, SlashAction.slash_mul,
          f.slash_eq_self hη]
      isBoundedOnSiegelDomains_slash' := fun δ' ↦ by
        rw [← SlashAction.slash_mul, ← map_mul]
        exact f.isBoundedOnSiegelDomains_slash (δ * δ') }
  map_add' f h := ext fun Ω ↦ congrFun (SlashAction.add_slash ρ.rep _ ⇑f ⇑h) Ω
  map_smul' a f := ext fun Ω ↦ congrFun (GLSymplectic_smul_slash ρ.rep _ a ⇑f) Ω

/-- The underlying function of the slash of a form by `δ ∈ Sp_{2g}(ℚ)` is `f ∣_ρ δ`. -/
@[simp]
theorem coe_slash (δ : GLSymplectic (Fin g) ℚ) (f : SiegelModularForm Γ ρ) :
    ⇑(slash δ f) = ⇑f ∣[ρ.rep] GLSymplectic.map (Fin g) (Rat.castHom ℝ) δ :=
  (rfl)

/-! ### Products -/

section Products

variable {W U : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U] {ρ' : Weight (Fin g) W}
  {σ : Weight (Fin g) U}

/-- **Products of forms through an equivariant bilinear map.** If `B : V × W → U` is bilinear with
`σ(A) B(v, w) = B(ρ(A) v, ρ'(A) w)` for every `A ∈ GL_g(ℂ)`, then for forms `f` of weight `ρ` and
`h` of weight `ρ'` on `Γ`, the function `Ω ↦ B(f(Ω), h(Ω))` is a form of weight `σ` on `Γ`. -/
noncomputable def map₂ (B : V →L[ℂ] W →L[ℂ] U)
    (hB : ∀ A v w, σ.rep A (B v w) = B (ρ.rep A v) (ρ'.rep A w)) (f : SiegelModularForm Γ ρ)
    (h : SiegelModularForm Γ ρ') : SiegelModularForm Γ σ where
  toFun Ω := B (f Ω) (h Ω)
  mdifferentiable' :=
    (Differentiable.comp_mdifferentiable B.differentiable f.mdifferentiable).clm_apply
      h.mdifferentiable
  slash_eq_self' γ hγ := by
    rw [← slash_inclusion, map₂_slash ρ.rep ρ'.rep σ.rep (fun v w ↦ B v w) hB, slash_inclusion,
      slash_inclusion, f.slash_eq_self hγ, h.slash_eq_self hγ]
  isBoundedOnSiegelDomains_slash' δ := by
    rw [← slash_inclusion, map₂_slash ρ.rep ρ'.rep σ.rep (fun v w ↦ B v w) hB, slash_inclusion,
      slash_inclusion]
    exact (f.isBoundedOnSiegelDomains_slash δ).clm_apply₂ B (h.isBoundedOnSiegelDomains_slash δ)

/-- The values of `map₂ B hB f h` are `B(f(Ω), h(Ω))`. -/
@[simp]
theorem map₂_apply (B : V →L[ℂ] W →L[ℂ] U)
    (hB : ∀ A v w, σ.rep A (B v w) = B (ρ.rep A v) (ρ'.rep A w)) (f : SiegelModularForm Γ ρ)
    (h : SiegelModularForm Γ ρ') (Ω : SiegelUpperHalfSpace g) :
    map₂ B hB f h Ω = B (f Ω) (h Ω) :=
  (rfl)

/-- **The product of scalar-valued forms**: the product of forms of weights `det^k` and `det^l` on
`Γ` is a form of weight `det^{k+l}` on `Γ`. -/
noncomputable def mul {k l : ℤ} (f : SiegelModularForm Γ (detWeight g k))
    (h : SiegelModularForm Γ (detWeight g l)) : SiegelModularForm Γ (detWeight g (k + l)) :=
  map₂ (ContinuousLinearMap.mul ℂ ℂ) (fun A a b ↦ by
    simp only [ContinuousLinearMap.mul_apply', detWeight_rep_apply, zpow_add₀ A.det_ne_zero]
    ring) f h

/-- The product of two scalar-valued forms is the pointwise product. -/
@[simp]
theorem coe_mul {k l : ℤ} (f : SiegelModularForm Γ (detWeight g k))
    (h : SiegelModularForm Γ (detWeight g l)) : ⇑(f.mul h) = ⇑f * ⇑h :=
  funext fun Ω ↦ by simp [mul]

/-- **The product of vector-valued forms of degree two**: multiplying binary forms
(`TauCeti.SiegelModularForm.rhoMul`) sends forms of weights `ρ_{k,j}` and `ρ_{k',j'}` on
`Γ ≤ Sp_4(ℝ)` to a form of weight `ρ_{k+k',j+j'}` on `Γ`. -/
noncomputable def vectorMul {Γ : Subgroup (GLSymplectic (Fin 2) ℝ)} {k k' : ℤ} {j j' : ℕ}
    (f : SiegelModularForm Γ (rho k j)) (h : SiegelModularForm Γ (rho k' j')) :
    SiegelModularForm Γ (rho (k + k') (j + j')) :=
  map₂ (LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ rhoMul j j'))
    (fun A v w ↦ by simpa using rho_rep_rhoMul k k' j j' A v w) f h

/-- The values of the product of vector-valued forms are the products of binary forms. -/
@[simp]
theorem vectorMul_apply {Γ : Subgroup (GLSymplectic (Fin 2) ℝ)} {k k' : ℤ} {j j' : ℕ}
    (f : SiegelModularForm Γ (rho k j)) (h : SiegelModularForm Γ (rho k' j'))
    (Ω : SiegelUpperHalfSpace 2) : f.vectorMul h Ω = rhoMul j j' (f Ω) (h Ω) := by
  simp [vectorMul]

end Products

/-! ### Constant forms -/

/-- A vector `v` fixed by every `ρ(A)` is the value of a constant form of weight `ρ` on every
`Γ`. -/
noncomputable def const (v : V) (hv : ∀ A, ρ.rep A v = v) : SiegelModularForm Γ ρ where
  toFun _ := v
  mdifferentiable' := mdifferentiable_const
  slash_eq_self' γ _ := funext fun Ω ↦ by rw [GLSymplectic_slash_apply, hv]
  isBoundedOnSiegelDomains_slash' δ := by
    convert isBoundedOnSiegelDomains_const v using 1
    exact funext fun Ω ↦ by rw [GLSymplectic_slash_apply, hv]

/-- The constant form with value `v` is the constant function `v`. -/
@[simp]
theorem coe_const (v : V) (hv : ∀ A, ρ.rep A v = v) :
    ⇑(const v hv : SiegelModularForm Γ ρ) = fun _ ↦ v :=
  (rfl)

/-- The constant function `1` is a form of weight `det^0`, the unit of the product of
scalar-valued forms. -/
noncomputable def one : SiegelModularForm Γ (detWeight g 0) :=
  const 1 fun A ↦ by simp

/-- The constant form `1` is the constant function `1`. -/
@[simp]
theorem coe_one : ⇑(one : SiegelModularForm Γ (detWeight g 0)) = 1 :=
  (rfl)

/-! ### The parity lemma -/

/-- If `-1 ∈ Γ`, every value of a form of weight `ρ` on `Γ` is fixed by `ρ(-1)`: slashing by `-1`
applies `ρ(-1)` to the values. -/
theorem rep_neg_one_apply
    (hΓ : ∀ γ : GLSymplectic (Fin g) ℝ, (γ : GL (Fin g ⊕ Fin g) ℝ) = -1 → γ ∈ Γ)
    (f : SiegelModularForm Γ ρ) (Ω : SiegelUpperHalfSpace g) : ρ.rep (-1) (f Ω) = f Ω := by
  let γ : GLSymplectic (Fin g) ℝ := ⟨-1, GLSymplectic.neg_mem (one_mem _)⟩
  have hγ : (γ : GL (Fin g ⊕ Fin g) ℝ) = -1 := (rfl)
  have h := f.slash_eq_self (hΓ γ hγ)
  rw [GLSymplectic_slash_of_coe_eq_neg_one ρ.rep (by rw [hγ, Units.val_neg, Units.val_one])] at h
  exact congrFun h Ω

/-- **The parity lemma.** If `-1 ∈ Γ` and `ρ(-1)` fixes no nonzero vector, then every Siegel
modular form of weight `ρ` on `Γ` is zero. The hypothesis on `ρ(-1)` cannot be weakened to
`ρ(-1) ≠ 1`: in genus one the constant `(1, 0)` is a nonzero form of weight `det^0 ⊕ det^1`, for
which `ρ(-1) = diag(1, -1)`. -/
theorem eq_zero_of_neg_one_mem
    (hΓ : ∀ γ : GLSymplectic (Fin g) ℝ, (γ : GL (Fin g ⊕ Fin g) ℝ) = -1 → γ ∈ Γ)
    (hρ : ∀ v : V, ρ.rep (-1) v = v → v = 0) (f : SiegelModularForm Γ ρ) : f = 0 :=
  ext fun Ω ↦ hρ _ (rep_neg_one_apply hΓ f Ω)

/-- **Scalar-valued forms of odd weight vanish.** If `-1 ∈ Γ` and `k g` is odd, every form of
weight `det^k` on `Γ` is zero, since `det^k(-1_g) = (-1)^{k g}`. This applies to the Siegel
modular group `Γ_g` (`TauCeti.GLSymplectic.mem_siegelModularGroup_of_coe_eq_neg_one`). -/
theorem scalar_eq_zero_of_odd
    (hΓ : ∀ γ : GLSymplectic (Fin g) ℝ, (γ : GL (Fin g ⊕ Fin g) ℝ) = -1 → γ ∈ Γ) {k : ℤ}
    (hk : Odd (k * g)) (f : SiegelModularForm Γ (detWeight g k)) : f = 0 := by
  refine eq_zero_of_neg_one_mem hΓ (fun z hz ↦ ?_) f
  rw [detWeight_rep_neg_one, hk.neg_one_zpow, LinearMap.smul_apply, LinearMap.id_apply,
    neg_one_smul] at hz
  exact neg_eq_self.1 hz

/-- **Vector-valued forms of degree two with odd `j` vanish.** If `-1 ∈ Γ` and `j` is odd, every
form of weight `ρ_{k,j}` on `Γ ≤ Sp_4(ℝ)` is zero, since `ρ_{k,j}(-1) = (-1)^j`. This applies to the
Siegel modular group `Γ_2` (`TauCeti.GLSymplectic.mem_siegelModularGroup_of_coe_eq_neg_one`). -/
theorem vector_eq_zero_of_odd {Γ : Subgroup (GLSymplectic (Fin 2) ℝ)}
    (hΓ : ∀ γ : GLSymplectic (Fin 2) ℝ, (γ : GL (Fin 2 ⊕ Fin 2) ℝ) = -1 → γ ∈ Γ) {k : ℤ} {j : ℕ}
    (hj : Odd j) (f : SiegelModularForm Γ (rho k j)) : f = 0 := by
  refine eq_zero_of_neg_one_mem hΓ (fun v hv ↦ ?_) f
  rw [rho_rep_neg_one, hj.neg_one_pow, LinearMap.smul_apply, LinearMap.id_apply, neg_one_smul]
    at hv
  exact neg_eq_self.1 hv

end SiegelModularForm

end TauCeti
