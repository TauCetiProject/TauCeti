/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.SlashActions
public import TauCeti.NumberTheory.ModularForms.Hilbert.Domain
public import TauCeti.Geometry.Shimura.AutomorphicBundles.ClassicalForms.Slash
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace

/-!
# Weights and the weight-`k` slash action for Hilbert modular forms

A weight for Hilbert modular forms over a totally real field `F` is an integer `k w` at each
infinite place `w`, all of the same parity. Its maximum is `k₀ = Weight.top k`, and
`Weight.m k w = (k₀ - k w) / 2` is a natural number with `k w + 2 m_w = k₀`; the weight is
parallel exactly when every `m_w` vanishes.

The group `gl2Pos F` of matrices with totally positive determinant acts on functions on the
Hilbert upper half-space by the weight-`k` slash in the arithmetic normalization
$$(f ∣_k γ)(z) = ∏_w σ_w(\det γ)^{k_w + m_w - 1} j(σ_w γ, z_w)^{-k_w} f(γ z),$$
where `σ_w` is the real embedding at `w` and `j` is Mathlib's `UpperHalfPlane.denom`. This is
the weight-`(k, m)` slash of Dembélé and Voight, *Explicit methods for Hilbert modular forms*,
arXiv:1010.5727v2, §7, equation (7.10). The multiplier is `slashFactor`; its cocycle identity
`slashFactor_mul` makes the slash a `SlashAction`, so Mathlib's notation `f ∣[k] γ` applies.

A scalar matrix `a` acts by `N(a)^(k₀ - 2)`, with the signed norm (`slash_scalar`); this rests on
`TauCeti.NumberField.InfinitePlace.prod_embedding_of_isReal_eq_norm`. On a product of
one-variable functions the slash is the product of Mathlib's one-variable slashes
`ModularForm.slash_apply`, up to the factor `∏_w σ_w(\det γ)^{m_w}` (`slash_prod_apply`); in
parallel weight that factor is `1` (`slash_parallel_prod_apply`). The slash preserves
holomorphy in the product complex structure (`mdifferentiable_slash`).

The multiplier is a unit-valued automorphy cocycle (`automorphyFactor`), and the slash is the
general automorphy-factor slash `TauCeti.AutomorphicBundles.slashActionOfAutomorphyFactor` of its
inverse (`slash_eq_slashActionOfAutomorphyFactor`). Each slash operator is complex-linear
(`slashLinearMap`) and invertible, with inverse the slash by the inverse matrix (`slashEquiv`).
-/

public section

open NumberField Matrix UpperHalfPlane
open scoped ModularForm Manifold

namespace TauCeti.HilbertModularForm

variable {F : Type*} [Field F]

/-- A weight for Hilbert modular forms: an integer at each infinite place, all of the same
parity. -/
structure Weight (F : Type*) [Field F] where
  /-- The weight at each infinite place. -/
  toFun : InfinitePlace F → ℤ
  /-- Any two of the weights differ by an even integer. -/
  even_sub' : ∀ v w, Even (toFun v - toFun w)

namespace Weight

instance : FunLike (Weight F) (InfinitePlace F) ℤ where
  coe := toFun
  coe_injective k l h := by cases k; cases l; congr

/-- A weight built from a function coerces back to that function. -/
@[simp]
theorem coe_mk (f : InfinitePlace F → ℤ) (h : ∀ v w, Even (f v - f w)) :
    ⇑(⟨f, h⟩ : Weight F) = f := (rfl)

/-- The structure projection is the coercion to a function. -/
@[simp]
theorem toFun_eq_coe (k : Weight F) : k.toFun = k := (rfl)

/-- Two weights agreeing at every place are equal. -/
@[ext]
theorem ext {k l : Weight F} (h : ∀ w, k w = l w) : k = l := DFunLike.ext _ _ h

/-- Any two of the weights differ by an even integer. -/
theorem even_sub (k : Weight F) (v w : InfinitePlace F) : Even (k v - k w) := k.even_sub' v w

/-- The parallel weight taking the value `a` at every place. -/
def parallel (a : ℤ) : Weight F := ⟨fun _ ↦ a, fun _ _ ↦ by simp⟩

/-- The parallel weight `a` is `a` at every place. -/
@[simp]
theorem parallel_apply (a : ℤ) (w : InfinitePlace F) : parallel (F := F) a w = a := (rfl)

/-- A weight is parallel when it takes the same value at every place. -/
def IsParallel (k : Weight F) : Prop := ∃ a, ∀ w, k w = a

/-- A weight is parallel exactly when it is `parallel a` for some integer `a`. -/
theorem isParallel_iff_exists_eq_parallel {k : Weight F} :
    k.IsParallel ↔ ∃ a, k = parallel a := by
  simp only [IsParallel, Weight.ext_iff, parallel_apply]

/-- The parallel weight `a` is parallel. -/
theorem isParallel_parallel (a : ℤ) : (parallel a : Weight F).IsParallel :=
  isParallel_iff_exists_eq_parallel.mpr ⟨a, rfl⟩

variable [NumberField F]

/-- The maximum `k₀` of the weights over the infinite places. -/
noncomputable def top (k : Weight F) : ℤ := Finset.univ.sup' Finset.univ_nonempty k

/-- Each weight is at most the maximum weight. -/
theorem le_top (k : Weight F) (w : InfinitePlace F) : k w ≤ k.top :=
  Finset.le_sup' k (Finset.mem_univ w)

/-- The maximum weight is attained at some place. -/
theorem exists_apply_eq_top (k : Weight F) : ∃ w, k w = k.top := by
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty k
  exact ⟨w, hw.symm⟩

/-- The maximum of the parallel weight `a` is `a`. -/
@[simp]
theorem top_parallel (a : ℤ) : (parallel a : Weight F).top = a :=
  Finset.sup'_const Finset.univ_nonempty a

/-- The defect `m_w = (k₀ - k_w) / 2` of the weight at a place. -/
noncomputable def m (k : Weight F) (w : InfinitePlace F) : ℤ := (k.top - k w) / 2

/-- The division defining `m` is exact, by the parity condition. -/
theorem two_mul_m (k : Weight F) (w : InfinitePlace F) : 2 * k.m w = k.top - k w := by
  obtain ⟨v, hv⟩ := k.exists_apply_eq_top
  rw [m, Int.mul_ediv_cancel' (hv ▸ k.even_sub v w).two_dvd]

/-- The weight and twice its defect add up to the maximum weight. -/
theorem apply_add_two_mul_m (k : Weight F) (w : InfinitePlace F) : k w + 2 * k.m w = k.top := by
  rw [two_mul_m]
  ring

/-- The defect of a weight is nonnegative. -/
theorem m_nonneg (k : Weight F) (w : InfinitePlace F) : 0 ≤ k.m w := by
  have := k.two_mul_m w
  linarith [k.le_top w]

/-- The defect vanishes exactly at the places where the weight is maximal. -/
theorem m_eq_zero_iff {k : Weight F} {w : InfinitePlace F} : k.m w = 0 ↔ k w = k.top := by
  constructor <;> intro h <;> linarith [k.two_mul_m w]

/-- The defects of a parallel weight vanish. -/
@[simp]
theorem m_parallel (a : ℤ) (w : InfinitePlace F) : (parallel a : Weight F).m w = 0 :=
  m_eq_zero_iff.mpr (by simp)

/-- A weight is parallel exactly when all its defects vanish. -/
theorem isParallel_iff_forall_m_eq_zero {k : Weight F} : k.IsParallel ↔ ∀ w, k.m w = 0 := by
  simp only [m_eq_zero_iff]
  refine ⟨fun ⟨a, ha⟩ w ↦ ?_, fun h ↦ ⟨k.top, h⟩⟩
  obtain ⟨v, hv⟩ := k.exists_apply_eq_top
  rw [ha w, ← hv, ha v]

end Weight

variable [IsTotallyReal F] [NumberField F]

/-- The multiplier of the weight-`k` slash in the arithmetic normalization:
`∏_w σ_w(det g)^(k_w + m_w - 1) j(σ_w g, z_w)^(-k_w)`. -/
noncomputable def slashFactor (k : Weight F) (g : gl2Pos F) (z : UpperHalfSpace F) : ℂ :=
  ∏ w, ((w.realEmbedding (det₀ g) : ℝ) : ℂ) ^ (k w + k.m w - 1) *
    denom (w.toGLReal g.val) (z w) ^ (-k w)

/-- The defining formula of the slash multiplier. -/
theorem slashFactor_def (k : Weight F) (g : gl2Pos F) (z : UpperHalfSpace F) :
    slashFactor k g z = ∏ w, ((w.realEmbedding (det₀ g) : ℝ) : ℂ) ^ (k w + k.m w - 1) *
      denom (w.toGLReal g.val) (z w) ^ (-k w) := (rfl)

/-- The slash multiplier never vanishes. -/
theorem slashFactor_ne_zero (k : Weight F) (g : gl2Pos F) (z : UpperHalfSpace F) :
    slashFactor k g z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun w _ ↦
    mul_ne_zero (zpow_ne_zero _ (by simp [det₀_ne_zero])) (zpow_ne_zero _ (denom_ne_zero _ _))

/-- The slash multiplier of the identity matrix is `1`. -/
@[simp]
theorem slashFactor_one (k : Weight F) (z : UpperHalfSpace F) : slashFactor k 1 z = 1 := by
  simp [slashFactor_def, denom_one]

/-- **The cocycle identity** for the slash multiplier. -/
theorem slashFactor_mul (k : Weight F) (g h : gl2Pos F) (z : UpperHalfSpace F) :
    slashFactor k (g * h) z = slashFactor k g (h • z) * slashFactor k h z := by
  simp only [slashFactor_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [denom_toGLReal_mul, det₀_mul, map_mul, Complex.ofReal_mul, mul_zpow, mul_zpow]
  ring

/-- The weight-`k` slash action of `gl2Pos F` on functions on the Hilbert upper half-space, in
the arithmetic normalization. -/
noncomputable instance : SlashAction (Weight F) (gl2Pos F) (UpperHalfSpace F → ℂ) where
  map k g f z := slashFactor k g z * f (g • z)
  zero_slash k g := funext fun z ↦ mul_zero _
  slash_one k f := funext fun z ↦ by simp
  slash_mul k g h f := funext fun z ↦ by
    simp only [slashFactor_mul, mul_smul]
    ring
  add_slash k g f f' := funext fun z ↦ mul_add _ _ _

/-- The value of a slashed function is the multiplier times the translated value. -/
theorem slash_apply (k : Weight F) (g : gl2Pos F) (f : UpperHalfSpace F → ℂ)
    (z : UpperHalfSpace F) : (f ∣[k] g) z = slashFactor k g z * f (g • z) := (rfl)

/-- The slashed function is the multiplier times the translated function. -/
theorem slash_def (k : Weight F) (g : gl2Pos F) (f : UpperHalfSpace F → ℂ) :
    f ∣[k] g = fun z ↦ slashFactor k g z * f (g • z) := (rfl)

/-- The slash action is complex-linear. -/
@[simp]
theorem smul_slash (k : Weight F) (g : gl2Pos F) (c : ℂ) (f : UpperHalfSpace F → ℂ) :
    (c • f) ∣[k] g = c • f ∣[k] g := by
  ext z
  simp only [slash_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The slash multiplier of the scalar matrix `a` is `N(a)^(k₀ - 2)`, with the signed norm. -/
theorem slashFactor_scalar (k : Weight F) (a : Fˣ) (z : UpperHalfSpace F) :
    slashFactor k (scalar F a) z = (Algebra.norm ℚ (a : F) : ℂ) ^ (k.top - 2) := by
  have hnorm := congrArg (fun x : ℝ ↦ (x : ℂ) ^ (k.top - 2))
    (TauCeti.NumberField.InfinitePlace.prod_embedding_of_isReal_eq_norm (a : F))
  simp only [Complex.ofReal_prod, Complex.ofReal_ratCast, ← Finset.prod_zpow] at hnorm
  rw [← hnorm, slashFactor_def]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have ha : ((w.realEmbedding (a : F) : ℝ) : ℂ) ≠ 0 := by simp
  have hdenom : denom (w.toGLReal (scalar F a).val) (z w) = w.realEmbedding (a : F) := by
    simp [UpperHalfPlane.denom, GeneralLinearGroup.map_scalar]
  -- The exponent bookkeeping: `k₀ - 2 = 2 (k_w + m_w - 1) - k_w`.
  have hexp : k.top - 2 = 2 * (k w + k.m w - 1) + -k w := by linarith [k.two_mul_m w]
  rw [hdenom, det₀_scalar, hexp, zpow_add₀ ha, _root_.zpow_mul]
  simp

/-- **A scalar matrix `a` acts by `N(a)^(k₀ - 2)`**, with the signed norm `N = N_{F/ℚ}`. -/
@[simp]
theorem slash_scalar (k : Weight F) (a : Fˣ) (f : UpperHalfSpace F → ℂ) :
    f ∣[k] scalar F a = (Algebra.norm ℚ (a : F) : ℂ) ^ (k.top - 2) • f := by
  ext z
  rw [slash_apply, slashFactor_scalar, scalar_smul, Pi.smul_apply, smul_eq_mul]

/-- **Comparison with the one-variable slash.** On a product of functions of one variable, the
slash is the product of Mathlib's one-variable weight-`k_w` slashes, times
`∏_w σ_w(det g)^(m_w)`. -/
theorem slash_prod_apply (k : Weight F) (g : gl2Pos F) (f : InfinitePlace F → ℍ → ℂ)
    (z : UpperHalfSpace F) :
    ((fun z ↦ ∏ w, f w (z w)) ∣[k] g) z =
      (∏ w, ((w.realEmbedding (det₀ g) : ℝ) : ℂ) ^ k.m w) *
        ∏ w, (f w ∣[k w] w.toGLReal g.val) (z w) := by
  rw [slash_apply, slashFactor_def, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have hpos := det_toGLReal_pos g w
  have hpos' : 0 < w.realEmbedding (det₀ g) := det_toGLReal g w ▸ hpos
  have hdet : ((w.realEmbedding (det₀ g) : ℝ) : ℂ) ≠ 0 := by simp [det₀_ne_zero]
  simp only [ModularForm.slash_apply, σ_eq_refl_of_det_pos hpos, ContinuousAlgEquiv.refl_apply,
    det_toGLReal, abs_of_pos hpos', smul_apply, zpow_sub₀ hdet, zpow_add₀ hdet]
  ring

/-- **Comparison with the one-variable slash in parallel weight.** On a product of functions of
one variable, the parallel weight-`a` slash is the product of Mathlib's one-variable weight-`a`
slashes. -/
theorem slash_parallel_prod_apply (a : ℤ) (g : gl2Pos F) (f : InfinitePlace F → ℍ → ℂ)
    (z : UpperHalfSpace F) :
    ((fun z ↦ ∏ w, f w (z w)) ∣[(Weight.parallel a : Weight F)] g) z =
      ∏ w, (f w ∣[a] w.toGLReal g.val) (z w) := by
  simp [slash_prod_apply]

/-- The slash multiplier is holomorphic in the product complex structure. -/
theorem mdifferentiable_slashFactor (k : Weight F) (g : gl2Pos F) :
    MDifferentiable (ModelWithCorners.pi fun _ : InfinitePlace F ↦ 𝓘(ℂ)) 𝓘(ℂ)
      (slashFactor k g) := by
  have : ContMDiff (ModelWithCorners.pi fun _ : InfinitePlace F ↦ 𝓘(ℂ)) 𝓘(ℂ) 1
      (slashFactor k g) := by
    simp only [funext (slashFactor_def k g)]
    refine contMDiff_finsetProd fun w _ ↦ contMDiff_const.mul ?_
    exact (contMDiff_denom_zpow _ _).comp (contMDiff_apply (i := w))
  exact ContMDiff.mdifferentiable this one_ne_zero

/-- **The slash preserves holomorphy** in the product complex structure. -/
theorem mdifferentiable_slash (k : Weight F) (g : gl2Pos F) {f : UpperHalfSpace F → ℂ}
    (hf : MDifferentiable (ModelWithCorners.pi fun _ : InfinitePlace F ↦ 𝓘(ℂ)) 𝓘(ℂ) f) :
    MDifferentiable (ModelWithCorners.pi fun _ : InfinitePlace F ↦ 𝓘(ℂ)) 𝓘(ℂ) (f ∣[k] g) := by
  rw [slash_def]
  exact (mdifferentiable_slashFactor k g).mul (hf.comp (mdifferentiable_const_smul g))

/-- The slash multiplier as a unit-valued automorphy cocycle. -/
noncomputable def automorphyFactor (k : Weight F) :
    AutomorphicBundles.AutomorphyFactor (gl2Pos F) (UpperHalfSpace F) ℂˣ where
  toFun g z := Units.mk0 (slashFactor k g z) (slashFactor_ne_zero k g z)
  map_one' z := Units.ext (slashFactor_one k z)
  map_mul' g h z := Units.ext (slashFactor_mul k g h z)

/-- The automorphy cocycle evaluates to the slash multiplier. -/
@[simp]
theorem coe_automorphyFactor_apply (k : Weight F) (g : gl2Pos F) (z : UpperHalfSpace F) :
    (automorphyFactor k g z : ℂ) = slashFactor k g z := (rfl)

/-- The arithmetic Hilbert slash is the general automorphy-factor slash of the inverse of
`automorphyFactor`, which that construction inverts back. -/
theorem slash_eq_slashActionOfAutomorphyFactor (k : Weight F) (g : gl2Pos F)
    (f : UpperHalfSpace F → ℂ) :
    f ∣[k] g = (AutomorphicBundles.slashActionOfAutomorphyFactor
      (V := ℂ) fun k ↦ (automorphyFactor k)⁻¹).map k g f := by
  ext z
  simp [slash_apply, AutomorphicBundles.slashActionOfAutomorphyFactor_map_apply, Units.smul_def]

/-- The weight-`k` slash operator by `g`, as a complex-linear map. -/
noncomputable def slashLinearMap (k : Weight F) (g : gl2Pos F) :
    (UpperHalfSpace F → ℂ) →ₗ[ℂ] (UpperHalfSpace F → ℂ) where
  toFun f := f ∣[k] g
  map_add' := SlashAction.add_slash k g
  map_smul' := smul_slash k g

/-- The slash linear map acts by the slash. -/
@[simp]
theorem slashLinearMap_apply (k : Weight F) (g : gl2Pos F) (f : UpperHalfSpace F → ℂ) :
    slashLinearMap k g f = f ∣[k] g := (rfl)

/-- The slash by the identity is the identity map. -/
@[simp]
theorem slashLinearMap_one (k : Weight F) : slashLinearMap k (1 : gl2Pos F) = LinearMap.id :=
  LinearMap.ext fun f ↦ by simp

/-- Slashing by `g * h` is slashing by `g` and then by `h`. -/
theorem slashLinearMap_mul (k : Weight F) (g h : gl2Pos F) :
    slashLinearMap k (g * h) = slashLinearMap k h ∘ₗ slashLinearMap k g :=
  LinearMap.ext fun f ↦ by simp [SlashAction.slash_mul]

/-- The slash by `g` as a complex-linear equivalence, with inverse the slash by `g⁻¹`. -/
noncomputable def slashEquiv (k : Weight F) (g : gl2Pos F) :
    (UpperHalfSpace F → ℂ) ≃ₗ[ℂ] (UpperHalfSpace F → ℂ) :=
  LinearEquiv.ofLinearMap (slashLinearMap k g) (slashLinearMap k g⁻¹)
    (by rw [← slashLinearMap_mul, inv_mul_cancel, slashLinearMap_one])
    (by rw [← slashLinearMap_mul, mul_inv_cancel, slashLinearMap_one])

/-- The slash equivalence acts by the slash. -/
@[simp]
theorem slashEquiv_apply (k : Weight F) (g : gl2Pos F) (f : UpperHalfSpace F → ℂ) :
    slashEquiv k g f = f ∣[k] g := (rfl)

/-- The inverse of the slash equivalence is the slash equivalence of the inverse matrix. -/
@[simp]
theorem slashEquiv_symm (k : Weight F) (g : gl2Pos F) :
    (slashEquiv k g).symm = slashEquiv k g⁻¹ :=
  (rfl)

end TauCeti.HilbertModularForm
