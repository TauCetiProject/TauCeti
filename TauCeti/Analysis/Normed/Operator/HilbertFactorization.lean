/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Convex.Cone.Extension
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Factorization through a Hilbert space

A bounded operator `T : X → Y` between normed spaces *factors through a Hilbert space with cost
at most `C`* (`ContinuousLinearMap.FactorsThroughHilbert T C`) if `T = S ∘ R` for bounded
operators `R : X → H` and `S : H → Y` through some Hilbert space `H` with `‖S‖ ‖R‖ ≤ C`.

For a Banach target `Y` this is decided by a quadratic test on pairs of finite families
(`ContinuousLinearMap.factorsThroughHilbert_iff`): `T` factors with cost at most `C` exactly when
`∑ⱼ |f yⱼ|² ≤ ∑ᵢ |f xᵢ|²` for every functional `f` implies `∑ⱼ ‖T yⱼ‖² ≤ C² ∑ᵢ ‖xᵢ‖²`.

Necessity (`ContinuousLinearMap.FactorsThroughHilbert.sum_norm_sq_le`) tests the hypothesis on
the functionals `⟪e, R ·⟫` for an orthonormal basis `e` of the span of the `R yⱼ`
(`TauCeti.sum_norm_sq_le_of_forall_sum_norm_inner_sq_le`). For sufficiency, the sandwich theorem
`TauCeti.exists_linearMap_sandwich_iff` gives a linear functional `L` on the span of the
functions `f ↦ |f x|²` on the dual with `‖T x‖² ≤ L |· x|² ≤ C² ‖x‖²`. Polarization turns `L` into
a positive semidefinite Hermitian form on `X`, the Hilbert space `H` is the completion of `X` for
this form, and `S` is the extension of `T` from the dense image of `X`.

## Main declarations

* `ContinuousLinearMap.FactorsThroughHilbert`: factorization through a Hilbert space with
  cost at most `C`.
* `ContinuousLinearMap.FactorsThroughHilbert.sum_norm_sq_le`: the quadratic test is necessary.
* `ContinuousLinearMap.factorsThroughHilbert_iff`: for a Banach target it is also sufficient.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Vol. II,
  Section 7.3.a, pp. 89–94.
* S. Kwapień, *Isomorphic characterizations of inner product spaces by orthogonal series with
  vector valued coefficients*, Studia Math. 44 (1972).
-/

public section

noncomputable section

open RCLike
open scoped NNReal ENNReal InnerProductSpace ComplexConjugate

universe v

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type v} {Y : Type*} [SeminormedAddCommGroup X]
  [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- `T` factors through a Hilbert space with cost at most `C`: `T = S ∘ R` for bounded operators
`R : X → H` and `S : H → Y` through a Hilbert space `H` with `‖S‖ ‖R‖ ≤ C`. The Hilbert space is
taken in the universe of `X`, which suffices by `ContinuousLinearMap.factorsThroughHilbert_iff`. -/
def FactorsThroughHilbert (T : X →L[𝕜] Y) (C : ℝ≥0∞) : Prop :=
  ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H) (_ : CompleteSpace H)
    (R : X →L[𝕜] H) (S : H →L[𝕜] Y), S.comp R = T ∧ ‖S‖ₑ * ‖R‖ₑ ≤ C

/-- **The quadratic test is necessary for Hilbert factorization.** If `T` factors through a
Hilbert space with cost at most `C` and `∑ⱼ |f yⱼ|² ≤ ∑ᵢ |f xᵢ|²` for every functional `f`, then
`∑ⱼ ‖T yⱼ‖² ≤ C² ∑ᵢ ‖xᵢ‖²`. -/
theorem FactorsThroughHilbert.sum_norm_sq_le {T : X →L[𝕜] Y} {C : ℝ≥0}
    (hT : T.FactorsThroughHilbert C) {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → X)
    (y : κ → X) (hxy : ∀ f : StrongDual 𝕜 X, ∑ j, ‖f (y j)‖ ^ 2 ≤ ∑ i, ‖f (x i)‖ ^ 2) :
    ∑ j, ‖T (y j)‖ ^ 2 ≤ (C : ℝ) ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  obtain ⟨H, _, _, _, R, S, rfl, hSR⟩ := hT
  have hSR' : ‖S‖ * ‖R‖ ≤ C := by
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at hSR
    exact_mod_cast hSR
  have key := TauCeti.sum_norm_sq_le_of_forall_sum_norm_inner_sq_le (𝕜 := 𝕜) (R ∘ x) (R ∘ y)
    fun z ↦ by simpa using hxy ((innerSL 𝕜 z).comp R)
  calc ∑ j, ‖S (R (y j))‖ ^ 2 ≤ ∑ j, ‖S‖ ^ 2 * ‖R (y j)‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm _) 2
    _ = ‖S‖ ^ 2 * ∑ j, ‖R (y j)‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ‖S‖ ^ 2 * ∑ i, ‖R (x i)‖ ^ 2 := by gcongr; exact key
    _ ≤ ‖S‖ ^ 2 * ∑ i, ‖R‖ ^ 2 * ‖x i‖ ^ 2 := by
        gcongr with i
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm _) 2
    _ = (‖S‖ * ‖R‖) ^ 2 * ∑ i, ‖x i‖ ^ 2 := by rw [mul_pow, mul_assoc, ← Finset.mul_sum]
    _ ≤ (C : ℝ) ^ 2 * ∑ i, ‖x i‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hSR' 2)
          (Finset.sum_nonneg fun i _ ↦ by positivity)

/-- A copy of `X` on which the proof of `ContinuousLinearMap.factorsThroughHilbert_iff` places the
Hilbert seminorm of the interpolating form. -/
private def Carrier (X : Type v) : Type v := X

omit [NormedSpace 𝕜 X] in
/-- A nonnegative combination of values of a function that is quadratic under real scalars is the
sum of its values along a finite family. -/
private lemma exists_fin_sum_eq_finsupp_sum (a : X →₀ ℝ≥0) [Module 𝕜 X] :
    ∃ (k : ℕ) (w : Fin k → X), ∀ N : X → ℝ, (∀ (t : ℝ) (z : X), N ((t : 𝕜) • z) = t ^ 2 * N z) →
      ∑ m, N (w m) = a.sum fun z r ↦ (r : ℝ) * N z := by
  let e := a.support.equivFin.symm
  refine ⟨a.support.card, fun m ↦ ((√(a (e m) : ℝ) : ℝ) : 𝕜) • (e m : X), fun N hN ↦ ?_⟩
  simp only [hN, Real.sq_sqrt (NNReal.coe_nonneg _)]
  rw [Finsupp.sum, ← Finset.sum_coe_sort a.support]
  exact e.sum_comp fun z : a.support ↦ (a z : ℝ) * N z

private lemma norm_map_ofReal_smul_sq {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (g : X →L[𝕜] Z) (t : ℝ) (z : X) : ‖g ((t : 𝕜) • z)‖ ^ 2 = t ^ 2 * ‖g z‖ ^ 2 := by
  rw [map_smul, norm_smul, norm_ofReal, mul_pow, sq_abs]

/-- The quadratic test for finite tuples gives the same inequality for nonnegative combinations
of the squared moduli. -/
private lemma sum_le_of_test {T : X →L[𝕜] Y} {C : ℝ≥0}
    (htest : ∀ (k l : ℕ) (x : Fin k → X) (y : Fin l → X),
      (∀ f : StrongDual 𝕜 X, ∑ j, ‖f (y j)‖ ^ 2 ≤ ∑ i, ‖f (x i)‖ ^ 2) →
      ∑ j, ‖T (y j)‖ ^ 2 ≤ (C : ℝ) ^ 2 * ∑ i, ‖x i‖ ^ 2)
    (a b : X →₀ ℝ≥0) (hab : ∀ f : StrongDual 𝕜 X,
      (a.sum fun z r ↦ (r : ℝ) * ‖f z‖ ^ 2) = b.sum fun z r ↦ (r : ℝ) * ‖f z‖ ^ 2) :
    (a.sum fun z r ↦ (r : ℝ) * ‖T z‖ ^ 2) ≤ b.sum fun z r ↦ (r : ℝ) * ((C : ℝ) ^ 2 * ‖z‖ ^ 2) := by
  obtain ⟨l, y, hy⟩ := exists_fin_sum_eq_finsupp_sum (𝕜 := 𝕜) a
  obtain ⟨k, x, hx⟩ := exists_fin_sum_eq_finsupp_sum (𝕜 := 𝕜) b
  have := htest k l x y fun f ↦ by
    have h₁ : ∑ m, ‖f (y m)‖ ^ 2 = a.sum fun z r ↦ (r : ℝ) * ‖f z‖ ^ 2 :=
      hy (fun z ↦ ‖f z‖ ^ 2) (norm_map_ofReal_smul_sq f)
    have h₂ : ∑ m, ‖f (x m)‖ ^ 2 = b.sum fun z r ↦ (r : ℝ) * ‖f z‖ ^ 2 :=
      hx (fun z ↦ ‖f z‖ ^ 2) (norm_map_ofReal_smul_sq f)
    rw [h₁, h₂, hab f]
  have h₁ : ∑ m, ‖T (y m)‖ ^ 2 = a.sum fun z r ↦ (r : ℝ) * ‖T z‖ ^ 2 :=
    hy (fun z ↦ ‖T z‖ ^ 2) (norm_map_ofReal_smul_sq T)
  have h₂ : ∑ m, ‖x m‖ ^ 2 = b.sum fun z r ↦ (r : ℝ) * ‖z‖ ^ 2 :=
    hx (fun z ↦ ‖z‖ ^ 2) (norm_map_ofReal_smul_sq (ContinuousLinearMap.id 𝕜 X))
  rw [h₁, h₂] at this
  refine this.trans_eq ?_
  rw [Finsupp.mul_sum]
  exact Finsupp.sum_congr fun z _ ↦ by ring

/-- **The interpolating functional.** Under the quadratic test, some linear functional `L` on the
real span of the functions `f ↦ ‖f z‖²` on the dual satisfies `‖T z‖² ≤ L ‖· z‖² ≤ C² ‖z‖²`. -/
private lemma exists_linearMap_sq_le {T : X →L[𝕜] Y} {C : ℝ≥0}
    (htest : ∀ (k l : ℕ) (x : Fin k → X) (y : Fin l → X),
      (∀ f : StrongDual 𝕜 X, ∑ j, ‖f (y j)‖ ^ 2 ≤ ∑ i, ‖f (x i)‖ ^ 2) →
      ∑ j, ‖T (y j)‖ ^ 2 ≤ (C : ℝ) ^ 2 * ∑ i, ‖x i‖ ^ 2) :
    ∃ L : Submodule.span ℝ (Set.range fun z (f : StrongDual 𝕜 X) ↦ ‖f z‖ ^ 2) →ₗ[ℝ] ℝ,
      ∀ z : X, ‖T z‖ ^ 2 ≤ L ⟨_, Submodule.subset_span ⟨z, rfl⟩⟩ ∧
        L ⟨_, Submodule.subset_span ⟨z, rfl⟩⟩ ≤ (C : ℝ) ^ 2 * ‖z‖ ^ 2 := by
  set q : X → StrongDual 𝕜 X → ℝ := fun z f ↦ ‖f z‖ ^ 2
  set V := Submodule.span ℝ (Set.range q)
  let qv : X → V := fun z ↦ ⟨q z, Submodule.subset_span ⟨z, rfl⟩⟩
  have hspan (v : V) : ∃ a b : X →₀ ℝ≥0,
      v = a.sum (fun z r ↦ (r : ℝ) • qv z) - b.sum (fun z r ↦ (r : ℝ) • qv z) := by
    refine TauCeti.exists_finsupp_sub_of_mem_span ?_
    have hrange : Set.range qv = ((↑) : V → StrongDual 𝕜 X → ℝ) ⁻¹' Set.range q := by
      ext w
      exact ⟨by rintro ⟨z, rfl⟩; exact ⟨z, rfl⟩, by rintro ⟨z, hz⟩; exact ⟨z, Subtype.ext hz⟩⟩
    rw [hrange, Submodule.span_span_coe_preimage]
    trivial
  obtain ⟨L, hLlow, hLup⟩ := (TauCeti.exists_linearMap_sandwich_iff qv qv (fun z ↦ ‖T z‖ ^ 2)
    (fun z ↦ (C : ℝ) ^ 2 * ‖z‖ ^ 2) hspan).2 fun a b hab ↦ sum_le_of_test htest a b fun f ↦ by
      simpa [Finsupp.sum, qv, q] using congrArg (fun v : V ↦ (v : StrongDual 𝕜 X → ℝ) f) hab
  exact ⟨L, fun z ↦ ⟨hLlow z, hLup z⟩⟩

omit [NormedSpace 𝕜 X] in
/-- **Complexifying a real form.** If a real form `β` on a complex or real vector space is
additive in its first variable, symmetric, satisfies `β (c x) y = re c β x y + im c β (i x) y`
and `β (i y) x = -β (i x) y`, then `β x y + i β (i x) y` is a Hermitian form, conjugate-linear in
its first variable, with real part `β`. -/
private lemma isHermitian_of_realForm [Module 𝕜 X] (β : X → X → ℝ)
    (hβ_add : ∀ x x' y, β (x + x') y = β x y + β x' y)
    (hβ_smul : ∀ (c : 𝕜) x y, β (c • x) y = re c * β x y + im c * β ((I : 𝕜) • x) y)
    (hβ_symm : ∀ x y, β y x = β x y) (hβ_I : ∀ x y, β ((I : 𝕜) • y) x = -β ((I : 𝕜) • x) y) :
    let ip : X → X → 𝕜 := fun x y ↦ (β x y : 𝕜) + I * (β ((I : 𝕜) • x) y : 𝕜)
    (∀ x y, conj (ip y x) = ip x y) ∧ (∀ x x' y, ip (x + x') y = ip x y + ip x' y) ∧
      (∀ x y (c : 𝕜), ip (c • x) y = conj c * ip x y) ∧ ∀ x, re (ip x x) = β x x := by
  -- `i (im i) = i` and `(im c) i² = -im c` hold both in `ℝ`, where `i = 0`, and in `ℂ`.
  have hI₁ : (I : 𝕜) * (im (I : 𝕜) : 𝕜) = I := by
    rcases I_eq_zero_or_im_I_eq_one (K := 𝕜) with h | h <;> simp [h]
  have hI₂ (c : 𝕜) : (im c : 𝕜) * I * I = -(im c : 𝕜) := by
    rcases I_mul_I (K := 𝕜) with h | h
    · have : im c = 0 := by simpa [h] using (I_im c).symm
      simp [this]
    · rw [mul_assoc, h]
      ring
  refine ⟨fun x y ↦ ?_, fun x x' y ↦ ?_, fun x y c ↦ ?_, fun x ↦ ?_⟩
  · simp only [map_add, map_mul, conj_ofReal, conj_I]
    rw [hβ_symm, hβ_I]
    push_cast
    ring
  · simp only [smul_add, hβ_add]
    push_cast
    ring
  · dsimp only
    rw [smul_smul, hβ_smul c x y, hβ_smul ((I : 𝕜) * c) x y, I_mul_re, mul_im, I_re, zero_mul,
      zero_add, conj_eq_re_sub_im]
    push_cast
    linear_combination ((re c : 𝕜) * (β ((I : 𝕜) • x) y : 𝕜)) * hI₁ +
      (β ((I : 𝕜) • x) y : 𝕜) * hI₂ c
  · simp

/-- **Polarization.** A real-linear functional `L` on the real span of the functions
`f ↦ ‖f z‖²` on the dual is `L ‖· x‖² = re (ip x x)` for a Hermitian form `ip` on `X`,
conjugate-linear in its first variable. -/
private lemma exists_hermitian_re_eq
    (L : Submodule.span ℝ (Set.range fun z (f : StrongDual 𝕜 X) ↦ ‖f z‖ ^ 2) →ₗ[ℝ] ℝ) :
    ∃ ip : X → X → 𝕜, (∀ x y, conj (ip y x) = ip x y) ∧
      (∀ x x' y, ip (x + x') y = ip x y + ip x' y) ∧
      (∀ x y (c : 𝕜), ip (c • x) y = conj c * ip x y) ∧
      ∀ x, re (ip x x) = L ⟨_, Submodule.subset_span ⟨x, rfl⟩⟩ := by
  let V := Submodule.span ℝ (Set.range fun z (f : StrongDual 𝕜 X) ↦ ‖f z‖ ^ 2)
  -- The real part of the polarized form, `β x y = L (f ↦ re ⟪f x, f y⟫)`.
  have hφ (x y : X) : (fun f : StrongDual 𝕜 X ↦ re ⟪f x, f y⟫_𝕜) ∈ V := by
    have : (fun f : StrongDual 𝕜 X ↦ re ⟪f x, f y⟫_𝕜) = (1 / 4 : ℝ) •
        ((fun f : StrongDual 𝕜 X ↦ ‖f (x + y)‖ ^ 2) - fun f ↦ ‖f (x - y)‖ ^ 2) := by
      ext f
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_add, map_sub,
        re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four]
      ring
    rw [this]
    exact V.smul_mem _ (V.sub_mem (Submodule.subset_span ⟨_, rfl⟩)
      (Submodule.subset_span ⟨_, rfl⟩))
  let β : X → X → ℝ := fun x y ↦ L ⟨_, hφ x y⟩
  obtain ⟨h_conj, h_add, h_smul, h_re⟩ := isHermitian_of_realForm (𝕜 := 𝕜) β
    (fun x x' y ↦ by
      simp only [β, ← map_add]
      congr 1
      ext f
      simp only [map_add, inner_add_left, Submodule.coe_add, Pi.add_apply])
    (fun c x y ↦ by
      simp only [β, ← smul_eq_mul, ← map_smul, ← map_add]
      congr 1
      ext f
      simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, map_smul,
        inner_smul_left]
      simp only [smul_eq_mul, mul_re, conj_re, conj_im, I_re]
      linear_combination -(im ⟪f x, f y⟫_𝕜) * I_im c)
    (fun x y ↦ by
      simp only [β]
      congr 2
      ext f
      exact inner_re_symm _ _)
    (fun x y ↦ by
      simp only [β, ← map_neg]
      congr 1
      ext f
      simp only [Submodule.coe_neg, Pi.neg_apply, map_smul, inner_smul_left]
      rw [← inner_conj_symm (f y) (f x)]
      simp only [mul_re, conj_re, conj_im, I_re]
      ring)
  exact ⟨_, h_conj, h_add, h_smul, fun x ↦ (h_re x).trans <|
    congrArg L <| Subtype.ext <| funext fun f ↦ inner_self_eq_norm_sq (f x)⟩

/-- **Completion of a dominating form.** If a Hermitian form `ip` on `X`, conjugate-linear in its
first variable, satisfies `‖T x‖² ≤ re (ip x x) ≤ C² ‖x‖²`, then `T` factors through the
completion of `X` for the seminorm `√(re (ip x x))` with cost at most `C`. -/
private lemma factorsThroughHilbert_of_hermitian [CompleteSpace Y] (T : X →L[𝕜] Y) (C : ℝ≥0)
    (ip : X → X → 𝕜) (h_conj : ∀ x y, conj (ip y x) = ip x y)
    (h_add : ∀ x x' y, ip (x + x') y = ip x y + ip x' y)
    (h_smul : ∀ x y (c : 𝕜), ip (c • x) y = conj c * ip x y)
    (hlow : ∀ x, ‖T x‖ ^ 2 ≤ re (ip x x)) (hup : ∀ x, re (ip x x) ≤ (C : ℝ) ^ 2 * ‖x‖ ^ 2) :
    T.FactorsThroughHilbert C := by
  -- The Hilbert seminorm lives on the copy `Carrier X`, which carries no norm of its own.
  let : AddCommGroup (Carrier X) := inferInstanceAs (AddCommGroup X)
  let : Module 𝕜 (Carrier X) := inferInstanceAs (Module 𝕜 X)
  let core : PreInnerProductSpace.Core 𝕜 (Carrier X) :=
    { inner := ip
      conj_inner_symm := h_conj
      re_inner_nonneg := fun x ↦ (sq_nonneg _).trans (hlow x)
      add_left := h_add
      smul_left := h_smul }
  let : SeminormedAddCommGroup (Carrier X) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (c := core)
  let : InnerProductSpace 𝕜 (Carrier X) := InnerProductSpace.ofCore core
  let toCarrier : X →ₗ[𝕜] Carrier X :=
    { toFun := fun x ↦ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let R₀ : X →ₗ[𝕜] UniformSpace.Completion (Carrier X) :=
    (UniformSpace.Completion.toComplL :
      Carrier X →L[𝕜] UniformSpace.Completion (Carrier X)).toLinearMap ∘ₗ toCarrier
  have hR₀ (x : X) : ‖R₀ x‖ ^ 2 = re (ip x x) := by
    -- `R₀ x` is the image of `x` in the completion; its squared norm is the form at `x`.
    change ‖((toCarrier x : Carrier X) : UniformSpace.Completion (Carrier X))‖ ^ 2 = _
    rw [UniformSpace.Completion.norm_coe, @norm_sq_eq_re_inner 𝕜]
    rfl
  have hdense : DenseRange R₀ := by
    -- `toCarrier` is the identity, so `R₀` is the inclusion into the completion.
    change DenseRange ((↑) : Carrier X → UniformSpace.Completion (Carrier X))
    exact UniformSpace.Completion.denseRange_coe
  have hbound (x : X) : ‖T x‖ ≤ 1 * ‖R₀ x‖ := by
    rw [one_mul, ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, hR₀]
    exact hlow x
  have hRbound (x : X) : ‖R₀ x‖ ≤ C * ‖x‖ := by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, hR₀, mul_pow]
    exact hup x
  let R : X →L[𝕜] UniformSpace.Completion (Carrier X) := R₀.mkContinuous C hRbound
  let S : UniformSpace.Completion (Carrier X) →L[𝕜] Y := (T : X →ₗ[𝕜] Y).extendOfNorm R₀
  refine ⟨UniformSpace.Completion (Carrier X), inferInstance, inferInstance, inferInstance, R, S,
    ?_, ?_⟩
  · ext x
    exact LinearMap.extendOfNorm_eq hdense ⟨1, hbound⟩ x
  · have hS : ‖S‖ ≤ 1 := LinearMap.opNorm_extendOfNorm_le hdense zero_le_one hbound
    have hR : ‖R‖ ≤ C := LinearMap.mkContinuous_norm_le _ C.coe_nonneg _
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm]
    simpa using mul_le_mul hS hR (norm_nonneg _) zero_le_one

/-- **Hilbert factorization by a quadratic test.** A bounded operator into a Banach space factors
through a Hilbert space with cost at most `C` exactly when, for all finite families `x` and `y`,
`∑ⱼ |f yⱼ|² ≤ ∑ᵢ |f xᵢ|²` for every functional `f` implies `∑ⱼ ‖T yⱼ‖² ≤ C² ∑ᵢ ‖xᵢ‖²`. -/
theorem factorsThroughHilbert_iff [CompleteSpace Y] (T : X →L[𝕜] Y) (C : ℝ≥0) :
    T.FactorsThroughHilbert C ↔ ∀ (k l : ℕ) (x : Fin k → X) (y : Fin l → X),
      (∀ f : StrongDual 𝕜 X, ∑ j, ‖f (y j)‖ ^ 2 ≤ ∑ i, ‖f (x i)‖ ^ 2) →
      ∑ j, ‖T (y j)‖ ^ 2 ≤ (C : ℝ) ^ 2 * ∑ i, ‖x i‖ ^ 2 :=
  ⟨fun hT _ _ x y hxy ↦ hT.sum_norm_sq_le x y hxy, fun htest ↦ by
    obtain ⟨L, hL⟩ := exists_linearMap_sq_le htest
    obtain ⟨ip, h_conj, h_add, h_smul, h_re⟩ := exists_hermitian_re_eq L
    exact factorsThroughHilbert_of_hermitian T C ip h_conj h_add h_smul
      (fun x ↦ (h_re x).symm ▸ (hL x).1) fun x ↦ (h_re x).symm ▸ (hL x).2⟩

end ContinuousLinearMap
