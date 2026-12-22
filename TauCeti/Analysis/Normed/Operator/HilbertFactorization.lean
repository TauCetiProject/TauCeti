/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.Algebra.Module.Complement
import TauCeti.Analysis.Convex.Cone.Extension
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.RCLike.Finsupp
import TauCeti.Analysis.RCLike.SesquilinearForm

/-!
# Factorization through a Hilbert space

A bounded operator `T : X → Y` between normed spaces *factors through a Hilbert space with cost
at most `C`* (`ContinuousLinearMap.FactorsThroughHilbert T C`) if `T = S ∘ R` for bounded
operators `R : X → H` and `S : H → Y` through some Hilbert space `H` with `‖S‖ ‖R‖ ≤ C`.

For a Banach target `Y` and a finite cost `C : ℝ≥0` this is decided by a quadratic test on pairs
of finite families (`ContinuousLinearMap.factorsThroughHilbert_iff`): `T` factors with cost at
most `C` exactly when `∑ⱼ |f yⱼ|² ≤ ∑ᵢ |f xᵢ|²` for every functional `f` implies
`∑ⱼ ‖T yⱼ‖² ≤ C² ∑ᵢ ‖xᵢ‖²`. In particular the universe of the Hilbert space does not matter there
(`ContinuousLinearMap.FactorsThroughHilbert.of_comp_eq`).

Necessity (`ContinuousLinearMap.FactorsThroughHilbert.sum_norm_sq_le`) tests the hypothesis on
the functionals `⟪e, R ·⟫` for an orthonormal basis `e` of the span of the `R yⱼ`
(`TauCeti.sum_norm_sq_le_of_forall_sum_norm_inner_sq_le`). For sufficiency, the sandwich theorem
`TauCeti.exists_linearMap_sandwich_iff` gives a linear functional `L` on the span of the
functions `f ↦ |f x|²` on the dual with `‖T x‖² ≤ L |· x|² ≤ C² ‖x‖²`. Polarization turns `L` into
a positive semidefinite Hermitian form on `X`, the Hilbert space `H` is the completion of `X` for
this form, and `S` is the extension of `T` from the dense image of `X`.

For the identity operator, a Hilbert factorization with cost at most `C` is equivalent to
a continuous linear equivalence to a Hilbert space with distortion at most `C`
(`ContinuousLinearMap.factorsThroughHilbert_id_iff`). This needs no completeness assumption
on the original normed space.

## Main declarations

* `ContinuousLinearMap.FactorsThroughHilbert`: factorization through a Hilbert space with
  cost at most `C`.
* `ContinuousLinearMap.factorsThroughHilbert_def`, `ContinuousLinearMap.FactorsThroughHilbert.intro`
  and `ContinuousLinearMap.FactorsThroughHilbert.mono`: unfolding, introduction and monotonicity in
  the cost.
* `ContinuousLinearMap.FactorsThroughHilbert.sum_norm_sq_le`: for a finite cost the quadratic test
  is necessary.
* `ContinuousLinearMap.factorsThroughHilbert_iff`: for a Banach target and a finite cost it is
  also sufficient.
* `ContinuousLinearMap.FactorsThroughHilbert.of_comp_eq`: for a Banach target and a finite cost, a
  factorization through a Hilbert space in any universe gives `FactorsThroughHilbert`.
* `ContinuousLinearMap.factorsThroughHilbert_id_iff`: identity factorization is equivalent to
  a Hilbert-space isomorphism with the same bound on the product of operator norms.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Vol. II,
  Section 7.3.a, pp. 89–94.
* S. Kwapień, *Isomorphic characterizations of inner product spaces by orthogonal series with
  vector valued coefficients*, Studia Math. 44 (1972).
-/

public section

noncomputable section

open RCLike
open scoped NNReal ENNReal InnerProductSpace

universe v

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type v} {Y : Type*} [SeminormedAddCommGroup X]
  [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- `T` factors through a Hilbert space with cost at most `C`: `T = S ∘ R` for bounded operators
`R : X → H` and `S : H → Y` through a Hilbert space `H` with `‖S‖ ‖R‖ ≤ C`. The Hilbert space is
taken in the universe of `X` for definiteness. For a Banach target `Y` and a finite cost, a
factorization through a Hilbert space in any universe also gives this predicate
(`ContinuousLinearMap.FactorsThroughHilbert.of_comp_eq`). -/
def FactorsThroughHilbert (T : X →L[𝕜] Y) (C : ℝ≥0∞) : Prop :=
  ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H) (_ : CompleteSpace H)
    (R : X →L[𝕜] H) (S : H →L[𝕜] Y), S.comp R = T ∧ ‖S‖ₑ * ‖R‖ₑ ≤ C

/-- Unfolding `ContinuousLinearMap.FactorsThroughHilbert`, for any cost `C : ℝ≥0∞` and any
normed target. -/
theorem factorsThroughHilbert_def {T : X →L[𝕜] Y} {C : ℝ≥0∞} :
    T.FactorsThroughHilbert C ↔ ∃ (H : Type v) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace 𝕜 H) (_ : CompleteSpace H) (R : X →L[𝕜] H) (S : H →L[𝕜] Y),
      S.comp R = T ∧ ‖S‖ₑ * ‖R‖ₑ ≤ C :=
  Iff.rfl

/-- A factorization `T = S ∘ R` through a Hilbert space `H` in the universe of `X` with
`‖S‖ ‖R‖ ≤ C` witnesses `T.FactorsThroughHilbert C`. -/
theorem FactorsThroughHilbert.intro {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {T : X →L[𝕜] Y} {C : ℝ≥0∞} (R : X →L[𝕜] H) (S : H →L[𝕜] Y)
    (hT : S.comp R = T) (hC : ‖S‖ₑ * ‖R‖ₑ ≤ C) : T.FactorsThroughHilbert C :=
  ⟨H, inferInstance, inferInstance, inferInstance, R, S, hT, hC⟩

/-- Hilbert factorization with cost at most `C` gives Hilbert factorization with any larger
cost. -/
theorem FactorsThroughHilbert.mono {T : X →L[𝕜] Y} {C C' : ℝ≥0∞}
    (hT : T.FactorsThroughHilbert C) (hC : C ≤ C') : T.FactorsThroughHilbert C' := by
  obtain ⟨H, _, _, _, R, S, hSR, hcost⟩ := hT
  exact .intro R S hSR (hcost.trans hC)

/-- The quadratic test for an explicit factorization `S ∘ R` through a Hilbert space `H` in any
universe. -/
private lemma sum_norm_sq_comp_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (R : X →L[𝕜] H) (S : H →L[𝕜] Y) {C : ℝ≥0} (hSR : ‖S‖ₑ * ‖R‖ₑ ≤ C) {ι κ : Type*}
    [Fintype ι] [Fintype κ] (x : ι → X) (y : κ → X)
    (hxy : ∀ f : StrongDual 𝕜 X, ∑ j, ‖f (y j)‖ ^ 2 ≤ ∑ i, ‖f (x i)‖ ^ 2) :
    ∑ j, ‖S (R (y j))‖ ^ 2 ≤ (C : ℝ) ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  have hSR' : ‖S‖ * ‖R‖ ≤ C := TauCeti.eNorm_mul_eNorm_le_coe_iff.1 hSR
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

/-- **The quadratic test is necessary for Hilbert factorization.** If `T` factors through a
Hilbert space with finite cost at most `C : ℝ≥0` and `∑ⱼ |f yⱼ|² ≤ ∑ᵢ |f xᵢ|²` for every
functional `f`, then `∑ⱼ ‖T yⱼ‖² ≤ C² ∑ᵢ ‖xᵢ‖²`. -/
theorem FactorsThroughHilbert.sum_norm_sq_le {T : X →L[𝕜] Y} {C : ℝ≥0}
    (hT : T.FactorsThroughHilbert C) {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → X)
    (y : κ → X) (hxy : ∀ f : StrongDual 𝕜 X, ∑ j, ‖f (y j)‖ ^ 2 ≤ ∑ i, ‖f (x i)‖ ^ 2) :
    ∑ j, ‖T (y j)‖ ^ 2 ≤ (C : ℝ) ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  obtain ⟨H, _, _, _, R, S, rfl, hSR⟩ := hT
  exact sum_norm_sq_comp_le R S hSR x y hxy

/-- A copy of `X` on which the proof of `ContinuousLinearMap.factorsThroughHilbert_iff` places the
Hilbert seminorm of the interpolating form. -/
private def Carrier (X : Type v) : Type v := X

/-- The quadratic test for finite tuples gives the same inequality for nonnegative combinations
of the squared moduli. -/
private lemma sum_le_of_test {T : X →L[𝕜] Y} {C : ℝ≥0}
    (htest : ∀ (k l : ℕ) (x : Fin k → X) (y : Fin l → X),
      (∀ f : StrongDual 𝕜 X, ∑ j, ‖f (y j)‖ ^ 2 ≤ ∑ i, ‖f (x i)‖ ^ 2) →
      ∑ j, ‖T (y j)‖ ^ 2 ≤ (C : ℝ) ^ 2 * ∑ i, ‖x i‖ ^ 2)
    (a b : X →₀ ℝ≥0) (hab : ∀ f : StrongDual 𝕜 X,
      (a.sum fun z r ↦ (r : ℝ) * ‖f z‖ ^ 2) = b.sum fun z r ↦ (r : ℝ) * ‖f z‖ ^ 2) :
    (a.sum fun z r ↦ (r : ℝ) * ‖T z‖ ^ 2) ≤ b.sum fun z r ↦ (r : ℝ) * ((C : ℝ) ^ 2 * ‖z‖ ^ 2) := by
  obtain ⟨l, y, hy⟩ := Finsupp.exists_fin_sum_eq_sum_mul 𝕜 a
  obtain ⟨k, x, hx⟩ := Finsupp.exists_fin_sum_eq_sum_mul 𝕜 b
  have := htest k l x y fun f ↦ by
    have h₁ : ∑ m, ‖f (y m)‖ ^ 2 = a.sum fun z r ↦ (r : ℝ) * ‖f z‖ ^ 2 :=
      hy (fun z ↦ ‖f z‖ ^ 2) (TauCeti.norm_map_ofReal_smul_sq f)
    have h₂ : ∑ m, ‖f (x m)‖ ^ 2 = b.sum fun z r ↦ (r : ℝ) * ‖f z‖ ^ 2 :=
      hx (fun z ↦ ‖f z‖ ^ 2) (TauCeti.norm_map_ofReal_smul_sq f)
    rw [h₁, h₂, hab f]
  have h₁ : ∑ m, ‖T (y m)‖ ^ 2 = a.sum fun z r ↦ (r : ℝ) * ‖T z‖ ^ 2 :=
    hy (fun z ↦ ‖T z‖ ^ 2) (TauCeti.norm_map_ofReal_smul_sq T)
  have h₂ : ∑ m, ‖x m‖ ^ 2 = b.sum fun z r ↦ (r : ℝ) * ‖z‖ ^ 2 :=
    hx (fun z ↦ ‖z‖ ^ 2) (TauCeti.norm_map_ofReal_smul_sq (ContinuousLinearMap.id 𝕜 X))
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

/-- **Completion of a dominating form.** For an operator `T` into a Banach space, if a Hermitian
sesquilinear form `a` on `X` satisfies `‖T x‖² ≤ re (a x x) ≤ C² ‖x‖²`, then `T` factors through
the completion of `X` for the seminorm `√(re (a x x))` with cost at most `C`. -/
private lemma factorsThroughHilbert_of_isSymm [CompleteSpace Y] (T : X →L[𝕜] Y) (C : ℝ≥0)
    (a : X →ₗ⋆[𝕜] X →ₗ[𝕜] 𝕜) (ha : a.IsSymm)
    (hlow : ∀ x, ‖T x‖ ^ 2 ≤ re (a x x)) (hup : ∀ x, re (a x x) ≤ (C : ℝ) ^ 2 * ‖x‖ ^ 2) :
    T.FactorsThroughHilbert C := by
  -- The Hilbert seminorm lives on the copy `Carrier X`, which carries no norm of its own.
  let : AddCommGroup (Carrier X) := inferInstanceAs (AddCommGroup X)
  let : Module 𝕜 (Carrier X) := inferInstanceAs (Module 𝕜 X)
  let core : PreInnerProductSpace.Core 𝕜 (Carrier X) :=
    LinearMap.sesqFormCore (V := Carrier X) a ha fun x ↦ (sq_nonneg _).trans (hlow x)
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
  have hR₀ (x : X) : ‖R₀ x‖ ^ 2 = re (a x x) := by
    -- `R₀ x` is the image of `x` in the completion; its squared norm is the form at `x`.
    change ‖((toCarrier x : Carrier X) : UniformSpace.Completion (Carrier X))‖ ^ 2 = _
    rw [UniformSpace.Completion.norm_coe, @norm_sq_eq_re_inner 𝕜]
    -- The inner product of `Carrier X` is `core.inner`, which is `a` by `sesqFormCore_inner`.
    exact congrArg re (LinearMap.sesqFormCore_inner (V := Carrier X) a ha _ x x)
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
    exact TauCeti.eNorm_mul_eNorm_le_coe_iff.2 <| by
      simpa using mul_le_mul hS hR (norm_nonneg _) zero_le_one

/-- **Hilbert factorization by a quadratic test.** A bounded operator into a Banach space factors
through a Hilbert space with finite cost at most `C : ℝ≥0` exactly when, for all finite families
`x` and `y`,
`∑ⱼ |f yⱼ|² ≤ ∑ᵢ |f xᵢ|²` for every functional `f` implies `∑ⱼ ‖T yⱼ‖² ≤ C² ∑ᵢ ‖xᵢ‖²`. -/
theorem factorsThroughHilbert_iff [CompleteSpace Y] (T : X →L[𝕜] Y) (C : ℝ≥0) :
    T.FactorsThroughHilbert C ↔ ∀ (k l : ℕ) (x : Fin k → X) (y : Fin l → X),
      (∀ f : StrongDual 𝕜 X, ∑ j, ‖f (y j)‖ ^ 2 ≤ ∑ i, ‖f (x i)‖ ^ 2) →
      ∑ j, ‖T (y j)‖ ^ 2 ≤ (C : ℝ) ^ 2 * ∑ i, ‖x i‖ ^ 2 :=
  ⟨fun hT _ _ x y hxy ↦ hT.sum_norm_sq_le x y hxy, fun htest ↦ by
    obtain ⟨L, hL⟩ := exists_linearMap_sq_le htest
    obtain ⟨a, ha, h_re⟩ := LinearMap.exists_isSymm_re_apply_self_eq
      (fun f : StrongDual 𝕜 X ↦ (f : X →ₗ[𝕜] 𝕜)) L
    exact factorsThroughHilbert_of_isSymm T C a ha
      (fun x ↦ (h_re x).symm ▸ (hL x).1) fun x ↦ (h_re x).symm ▸ (hL x).2⟩

/-- **Hilbert factorization in any universe.** For a Banach target and a finite cost `C : ℝ≥0`,
a factorization `T = S ∘ R` through a Hilbert space `H` in any universe with `‖S‖ ‖R‖ ≤ C`
witnesses `T.FactorsThroughHilbert C`. -/
theorem FactorsThroughHilbert.of_comp_eq [CompleteSpace Y] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {T : X →L[𝕜] Y} {C : ℝ≥0} (R : X →L[𝕜] H) (S : H →L[𝕜] Y)
    (hT : S.comp R = T) (hC : ‖S‖ₑ * ‖R‖ₑ ≤ C) : T.FactorsThroughHilbert C :=
  (factorsThroughHilbert_iff T C).2 fun _ _ x y hxy ↦ hT ▸ sum_norm_sq_comp_le R S hC x y hxy

section Identity

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The identity factors through a Hilbert space with cost at most `C` exactly when there is
a continuous linear equivalence to a Hilbert space with distortion at most `C`.
The Hilbert space can be taken in the universe of the original space. -/
theorem factorsThroughHilbert_id_iff (C : ℝ≥0∞) :
    (ContinuousLinearMap.id 𝕜 E).FactorsThroughHilbert C ↔
      ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
        (_ : CompleteSpace H) (e : E ≃L[𝕜] H),
        ‖e.toContinuousLinearMap‖ₑ * ‖e.symm.toContinuousLinearMap‖ₑ ≤ C := by
  constructor
  · intro h
    obtain ⟨H, _, _, _, R, S, hSR, hcost⟩ := factorsThroughHilbert_def.mp h
    have hleft : Function.LeftInverse S R := fun x ↦ by
      simpa only [comp_apply, id_apply] using congrArg (fun T : E →L[𝕜] E ↦ T x) hSR
    have hclosed : IsClosed (R.range : Set H) :=
      (R.closedComplemented_range_of_leftInverse S hleft).isClosed
    let : CompleteSpace R.range := hclosed.completeSpace_coe
    have h₁ : R.rangeRestrict.comp (S.comp R.range.subtypeL) =
        ContinuousLinearMap.id 𝕜 R.range := by
      apply ContinuousLinearMap.ext
      intro y
      apply Subtype.ext
      obtain ⟨x, hx⟩ := y.property
      have hx' : R x = (y : H) := by simpa only [coe_coe] using hx
      simpa only [comp_apply, coe_codRestrict_apply, Submodule.subtypeL_apply, id_apply,
        Subtype.coe_mk, ← hx'] using congrArg R (hleft x)
    have h₂ : (S.comp R.range.subtypeL).comp R.rangeRestrict = ContinuousLinearMap.id 𝕜 E := by
      ext x
      simpa only [comp_apply, coe_codRestrict_apply, Submodule.subtypeL_apply, id_apply]
        using hleft x
    let e := ContinuousLinearEquiv.ofContinuousLinearMap R.rangeRestrict
      (S.comp R.range.subtypeL) h₁ h₂
    have hR : ‖R.rangeRestrict‖ ≤ ‖R‖ := by
      exact R.rangeRestrict.opNorm_le_bound (norm_nonneg _) fun x ↦ by
        rw [← Submodule.norm_coe, coe_codRestrict_apply]
        exact R.le_opNorm x
    have hS : ‖S.comp R.range.subtypeL‖ ≤ ‖S‖ := by
      refine (S.opNorm_comp_le _).trans ?_
      simpa using mul_le_mul_of_nonneg_left R.range.norm_subtypeL_le (norm_nonneg S)
    refine ⟨R.range, inferInstance, inferInstance, inferInstance, e, ?_⟩
    simp only [e, ContinuousLinearEquiv.toContinuousLinearMap_ofContinuousLinearMap,
      ContinuousLinearEquiv.symm_ofContinuousLinearMap]
    exact (mul_le_mul'
      (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hR)
      (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hS)).trans
      (by simpa only [mul_comm] using hcost)
  · rintro ⟨H, _, _, _, e, hcost⟩
    exact .intro e.toContinuousLinearMap e.symm.toContinuousLinearMap
      (by ext x; exact e.symm_apply_apply x) (by simpa only [mul_comm] using hcost)

end Identity

end ContinuousLinearMap
