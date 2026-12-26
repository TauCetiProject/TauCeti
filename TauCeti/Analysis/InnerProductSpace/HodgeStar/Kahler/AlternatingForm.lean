/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Primitive
public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
import TauCeti.Algebra.DirectSum.Internal

/-!
# The Lefschetz operators on alternating forms

Let `V` be a finite-dimensional real inner product space with an orthogonal almost complex
structure `J` of complex dimension `n`, and let `ω(u, w) = ⟪J u, w⟫` be its Kähler form, the
alternating two-form of the Kähler two-vector `TauCeti.AlmostComplexStructure.kahlerForm`. At a
point of a Hermitian manifold, `V` is the tangent space and the continuous alternating forms
`V [⋀^Fin k]→L[ℝ] ℝ` are the fibres of the bundle of `k`-forms. This file carries the pointwise
Lefschetz algebra of `⋀ V` to these fibres along the musical identification
`TauCeti.alternatingFormEquiv`, which turns the inner product of `⋀ᵏ V` into the pointwise inner
product of forms `TauCeti.alternatingFormInner` and the exterior product into the wedge product of
forms.

* The **Lefschetz operator** on forms (`TauCeti.AlmostComplexStructure.formLefschetz`) is
  `L α = α ∧ ω`, and its powers (`TauCeti.AlmostComplexStructure.formLefschetzPow`) are
  `Lʲ α = α ∧ ωʲ`, with `ωʲ` the wedge power `ContinuousAlternatingMap.wedgePow`.
* The **dual Lefschetz operator** `Λ` (`TauCeti.AlmostComplexStructure.formDualLefschetz`) is the
  adjoint of `L` for the inner product of forms, and is the contraction with `ω`:
  `Λ α = (1/2) ∑ᵢ ι_{J bᵢ} ι_{bᵢ} α` for every orthonormal basis `b`. On two-forms,
  `Λ β = ⟨ω, β⟩`, so `⟨ω, β⟩ = (1/2) ∑ᵢ β(bᵢ, J bᵢ)`
  (`TauCeti.AlmostComplexStructure.alternatingFormInner_alternatingFormEquiv_kahlerForm_eq_sum`).
* They satisfy `[Λ, L] = (n - k) Id` on `k`-forms, and **pointwise hard Lefschetz** holds:
  `Lʲ` is injective on `k`-forms when `k + j ≤ n`, and `L^(n-k)` is a linear isomorphism from
  `k`-forms onto `(2n - k)`-forms.
* The **primitive forms** (`TauCeti.AlmostComplexStructure.formPrimitive`) are the kernel of
  `L^(n+1-k)`, equivalently, in degrees at least two, the kernel of `Λ`. The **Lefschetz
  decomposition** writes every `k`-form uniquely as `∑ᵢ ωⁱ ∧ pᵢ` with `pᵢ` primitive
  (`TauCeti.AlmostComplexStructure.isInternal_formLefschetzSummand`), the summands being pairwise
  orthogonal.

These are the operators `L = ω ∧ ·` and `Λ` acting on differential forms of a Hermitian manifold:
the commutator `[Λ, L]` and the primitive decomposition hold pointwise, using no closedness of
`ω`, while on a compact Kähler manifold, where `L` and `Λ` commute with the Laplacian, the
pointwise isomorphism `L^(n-k)` is what passes to harmonic forms in the hard Lefschetz theorem.

## Implementation notes

The operators are defined by conjugating the operators on exterior powers
(`TauCeti.AlmostComplexStructure.lefschetz`, `TauCeti.AlmostComplexStructure.dualLefschetz`,
`TauCeti.AlmostComplexStructure.lefschetzPow`) with `TauCeti.alternatingFormEquiv`, through
`LinearEquiv.arrowCongr`. The formulas `L α = α ∧ ω` and `Lʲ α = α ∧ ωʲ` then follow from
`TauCeti.alternatingFormEquiv_wedge` and the expressions of `L` and `Lʲ` on `⋀ V` as wedges with
`ω` and `ωʲ` on the right (`TauCeti.AlmostComplexStructure.lefschetz_eq_wedge`,
`TauCeti.AlmostComplexStructure.lefschetzPow_eq_wedge`), which hold because `ω` is central; the
wedge with `ω` on the right lands in degree `k + 2` without a reindexing of the arguments.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Springer (2005), §1.2 and §3.1.
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley (1978), Chapter 0, §7.
-/

public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace TauCeti.AlmostComplexStructure

variable (J : AlmostComplexStructure V)

/-! ### The Lefschetz operator and its powers -/

/-- The **Lefschetz operator on alternating forms**, `L α = α ∧ ω` with `ω` the Kähler form of `J`
(`TauCeti.AlmostComplexStructure.formLefschetz_apply`): the Lefschetz operator
`TauCeti.AlmostComplexStructure.lefschetz` of `⋀ V`, transported to forms along
`TauCeti.alternatingFormEquiv`. -/
def formLefschetz (k : ℕ) : (V [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] V [⋀^Fin (k + 2)]→L[ℝ] ℝ :=
  (alternatingFormEquiv V k).arrowCongr (alternatingFormEquiv V (k + 2)) (J.lefschetz k)

/-- The Lefschetz operator on forms is the Lefschetz operator of `⋀ V` on the form of a
`k`-vector. -/
@[simp]
theorem formLefschetz_alternatingFormEquiv (k : ℕ) (x : ⋀[ℝ]^k V) :
    J.formLefschetz k (alternatingFormEquiv V k x) =
      alternatingFormEquiv V (k + 2) (J.lefschetz k x) := by
  simp [formLefschetz]

/-- The Lefschetz operator on forms is the Lefschetz operator of `⋀ V` conjugated by the
musical identification. -/
private theorem coe_formLefschetz (k : ℕ) :
    ⇑(J.formLefschetz k) =
      alternatingFormEquiv V (k + 2) ∘ J.lefschetz k ∘ (alternatingFormEquiv V k).symm :=
  funext fun _ ↦ LinearEquiv.arrowCongr_apply _ _ _ _

/-- **The Lefschetz operator is the wedge with the Kähler form**: `L α = α ∧ ω`, where
`ω(u, w) = ⟪J u, w⟫` for orthogonal `J`. -/
theorem formLefschetz_apply (k : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    J.formLefschetz k α = α.wedge (alternatingFormEquiv V 2 J.kahlerForm) := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V k).surjective α
  rw [formLefschetz_alternatingFormEquiv, lefschetz_eq_wedge, alternatingFormEquiv_wedge]

/-- The **powers of the Lefschetz operator on alternating forms**, `Lʲ α = α ∧ ωʲ`
(`TauCeti.AlmostComplexStructure.formLefschetzPow_apply`): the powers
`TauCeti.AlmostComplexStructure.lefschetzPow` of the Lefschetz operator of `⋀ V`, transported to
forms. -/
def formLefschetzPow (j k : ℕ) : (V [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] V [⋀^Fin (k + 2 * j)]→L[ℝ] ℝ :=
  (alternatingFormEquiv V k).arrowCongr (alternatingFormEquiv V (k + 2 * j)) (J.lefschetzPow j k)

/-- The powers of the Lefschetz operator on forms are those of `⋀ V` on the form of a
`k`-vector. -/
@[simp]
theorem formLefschetzPow_alternatingFormEquiv (j k : ℕ) (x : ⋀[ℝ]^k V) :
    J.formLefschetzPow j k (alternatingFormEquiv V k x) =
      alternatingFormEquiv V (k + 2 * j) (J.lefschetzPow j k x) := by
  simp [formLefschetzPow]

/-- The powers of the Lefschetz operator on forms are those of `⋀ V` conjugated by the musical
identification. -/
private theorem coe_formLefschetzPow (j k : ℕ) :
    ⇑(J.formLefschetzPow j k) =
      alternatingFormEquiv V (k + 2 * j) ∘ J.lefschetzPow j k ∘ (alternatingFormEquiv V k).symm :=
  funext fun _ ↦ LinearEquiv.arrowCongr_apply _ _ _ _

/-- The form of the power `ωʲ ∈ ⋀²ʲ V` of the Kähler two-vector
(`TauCeti.AlmostComplexStructure.kahlerFormPow`) is the wedge power `ωʲ` of the Kähler two-form,
the power from which the normalized Kähler power
`TauCeti.AlmostComplexStructure.kahlerPowerForm` is built. -/
theorem alternatingFormEquiv_kahlerFormPow (j : ℕ) :
    alternatingFormEquiv V (2 * j) (J.kahlerFormPow j) =
      (alternatingFormEquiv V 2 J.kahlerForm).wedgePow j := by
  induction j with
  | zero =>
    ext v
    -- `ω⁰ = 1` is the empty wedge, whose Gram determinant with itself is `1`.
    have h : J.kahlerFormPow 0 = ιMulti ℝ (2 * 0) v := Subtype.ext (by simp)
    rw [alternatingFormEquiv_apply, h, inner_ιMulti_ιMulti]
    simp
  | succ j ih =>
    -- `⋀²⁽ʲ⁺¹⁾ V` and `⋀²ʲ⁺² V` agree because `2 * (j + 1)` reduces definitionally to
    -- `2 * j + 2`, the same reduction `ContinuousAlternatingMap.wedgePow_succ` uses.
    have h : J.kahlerFormPow (j + 1) =
        exteriorPower.wedge ℝ V (2 * j) 2 (J.kahlerFormPow j) J.kahlerForm :=
      Subtype.ext (by rw [coe_kahlerFormPow, coe_wedge, coe_kahlerFormPow, pow_succ])
    rw [h]
    refine (alternatingFormEquiv_wedge (J.kahlerFormPow j) J.kahlerForm).trans ?_
    rw [ih, ContinuousAlternatingMap.wedgePow_succ, ContinuousAlternatingMap.wedge_def]

/-- **The powers of the Lefschetz operator are wedges with the powers of the Kähler form**:
`Lʲ α = α ∧ ωʲ`, with `ωʲ` the wedge power `ContinuousAlternatingMap.wedgePow`. -/
theorem formLefschetzPow_apply (j k : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    J.formLefschetzPow j k α =
      α.wedge ((alternatingFormEquiv V 2 J.kahlerForm).wedgePow j) := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V k).surjective α
  rw [formLefschetzPow_alternatingFormEquiv, lefschetzPow_eq_wedge, alternatingFormEquiv_wedge,
    alternatingFormEquiv_kahlerFormPow]

/-- `L⁰` is the identity on forms. -/
theorem formLefschetzPow_zero_apply (k : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    J.formLefschetzPow 0 k α = α := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V k).surjective α
  rw [formLefschetzPow_alternatingFormEquiv]
  exact congrArg (alternatingFormEquiv V k) (Subtype.ext (J.coe_lefschetzPow_zero_apply k x))

/-- `L^(j+1) = L ∘ Lʲ` on forms. -/
theorem formLefschetzPow_succ_apply (j k : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    J.formLefschetzPow (j + 1) k α = J.formLefschetz (k + 2 * j) (J.formLefschetzPow j k α) := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V k).surjective α
  rw [formLefschetzPow_alternatingFormEquiv, formLefschetzPow_alternatingFormEquiv,
    formLefschetz_alternatingFormEquiv]
  exact congrArg (alternatingFormEquiv V _) (Subtype.ext (J.coe_lefschetzPow_succ_apply j k x))

/-! ### The dual Lefschetz operator -/

/-- The **dual Lefschetz operator on alternating forms** `Λ`, the adjoint of the Lefschetz operator
`L = · ∧ ω` for the inner product of forms
(`TauCeti.AlmostComplexStructure.alternatingFormInner_formLefschetz_left`): the dual Lefschetz
operator `TauCeti.AlmostComplexStructure.dualLefschetz` of `⋀ V`, transported to forms. -/
def formDualLefschetz (k : ℕ) : (V [⋀^Fin (k + 2)]→L[ℝ] ℝ) →ₗ[ℝ] V [⋀^Fin k]→L[ℝ] ℝ :=
  (alternatingFormEquiv V (k + 2)).arrowCongr (alternatingFormEquiv V k) (J.dualLefschetz k)

/-- The dual Lefschetz operator on forms is the dual Lefschetz operator of `⋀ V` on the form of a
`(k + 2)`-vector. -/
@[simp]
theorem formDualLefschetz_alternatingFormEquiv (k : ℕ) (x : ⋀[ℝ]^(k + 2) V) :
    J.formDualLefschetz k (alternatingFormEquiv V (k + 2) x) =
      alternatingFormEquiv V k (J.dualLefschetz k x) := by
  simp [formDualLefschetz]

/-- **`Λ` is the adjoint of `L`** for the inner product of forms: `⟨L α, β⟩ = ⟨α, Λ β⟩`. -/
theorem alternatingFormInner_formLefschetz_left (k : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℝ)
    (β : V [⋀^Fin (k + 2)]→L[ℝ] ℝ) :
    alternatingFormInner V (k + 2) (J.formLefschetz k α) β =
      alternatingFormInner V k α (J.formDualLefschetz k β) := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V k).surjective α
  obtain ⟨y, rfl⟩ := (alternatingFormEquiv V (k + 2)).surjective β
  simp [alternatingFormInner_alternatingFormEquiv, inner_lefschetz_left]

/-- `⟨Λ β, α⟩ = ⟨β, L α⟩`. -/
theorem alternatingFormInner_formDualLefschetz_left (k : ℕ) (β : V [⋀^Fin (k + 2)]→L[ℝ] ℝ)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormInner V k (J.formDualLefschetz k β) α =
      alternatingFormInner V (k + 2) β (J.formLefschetz k α) := by
  rw [alternatingFormInner_comm, ← alternatingFormInner_formLefschetz_left,
    alternatingFormInner_comm]

/-- **`Λ` is the contraction with the Kähler form**: in every orthonormal basis `b`,
`Λ α = (1/2) ∑ᵢ ι_{J bᵢ} ι_{bᵢ} α`, where `ι_u` is the interior product by `u`. -/
theorem formDualLefschetz_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (k : ℕ)
    (α : V [⋀^Fin (k + 2)]→L[ℝ] ℝ) :
    J.formDualLefschetz k α = (2⁻¹ : ℝ) • ∑ i, ((α.curryLeft (b i)).curryLeft (J (b i))) := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V (k + 2)).surjective α
  simp [dualLefschetz_eq_sum J b, alternatingFormEquiv_koszulDifferential]

/-- The bilinear map `(a, c) ↦ ι_{J c} ι_a α` of a `(k + 2)`-form `α`, whose metric trace is `2 Λ α`
(`TauCeti.AlmostComplexStructure.formDualLefschetz_eq_smul_metricTrace`). -/
def formDualLefschetzBilin (k : ℕ) (α : V [⋀^Fin (k + 2)]→L[ℝ] ℝ) :
    LinearMap.BilinMap ℝ V (V [⋀^Fin k]→L[ℝ] ℝ) :=
  LinearMap.mk₂ ℝ (fun a c ↦ (α.curryLeft a).curryLeft (J c))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

omit [FiniteDimensional ℝ V] in
/-- The value of `TauCeti.AlmostComplexStructure.formDualLefschetzBilin`. -/
@[simp]
theorem formDualLefschetzBilin_apply (k : ℕ) (α : V [⋀^Fin (k + 2)]→L[ℝ] ℝ) (a c : V) :
    J.formDualLefschetzBilin k α a c = (α.curryLeft a).curryLeft (J c) :=
  (rfl)

/-- **`Λ` is half a metric trace**: `Λ α = (1/2)` times the metric trace of the bilinear map
`(a, c) ↦ ι_{J c} ι_a α`. -/
theorem formDualLefschetz_eq_smul_metricTrace (k : ℕ) (α : V [⋀^Fin (k + 2)]→L[ℝ] ℝ) :
    J.formDualLefschetz k α = (2⁻¹ : ℝ) • LinearMap.BilinMap.metricTrace
      (J.formDualLefschetzBilin k α) := by
  rw [J.formDualLefschetz_eq_sum (stdOrthonormalBasis ℝ V),
    LinearMap.BilinMap.metricTrace_eq_sum _ (stdOrthonormalBasis ℝ V)]
  simp

/-- **`Λ` in an arbitrary basis**: `Λ α = (1/2) ∑ᵢ ι_{J bᵢ'} ι_{bᵢ} α` for every basis `b` of
`V`, where `b'` is its dual basis for the inner product and `ι_u` is the interior product by `u`.
For an orthonormal basis `b' = b`, and this is
`TauCeti.AlmostComplexStructure.formDualLefschetz_eq_sum`. -/
theorem formDualLefschetz_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (k : ℕ) (α : V [⋀^Fin (k + 2)]→L[ℝ] ℝ) :
    J.formDualLefschetz k α = (2⁻¹ : ℝ) • ∑ i, (α.curryLeft (b i)).curryLeft
      (J (LinearMap.BilinForm.dualBasis (innerₗ V) TauCeti.nondegenerate_inner b i)) := by
  rw [J.formDualLefschetz_eq_smul_metricTrace k α,
    LinearMap.BilinMap.metricTrace_eq_sum_dualBasis _ b]
  simp

/-- **On two-forms, `Λ` is the inner product with the Kähler form**: `Λ β = ⟨ω, β⟩`, read as a
constant function. -/
theorem formDualLefschetz_zero_apply (β : V [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 0 → V) :
    J.formDualLefschetz 0 β v =
      alternatingFormInner V 2 (alternatingFormEquiv V 2 J.kahlerForm) β := by
  obtain ⟨y, rfl⟩ := (alternatingFormEquiv V 2).surjective β
  simp [alternatingFormEquiv_apply, inner_dualLefschetz_left, lefschetz_zero_ιMulti,
    alternatingFormInner_alternatingFormEquiv, real_inner_comm]

/-- **The inner product with the Kähler form in an orthonormal basis**:
`⟨ω, β⟩ = (1/2) ∑ᵢ β(bᵢ, J bᵢ)` for every two-form `β` and every orthonormal basis `b`. -/
theorem alternatingFormInner_alternatingFormEquiv_kahlerForm_eq_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (β : V [⋀^Fin 2]→L[ℝ] ℝ) :
    alternatingFormInner V 2 (alternatingFormEquiv V 2 J.kahlerForm) β =
      2⁻¹ * ∑ i, β ![b i, J (b i)] := by
  rw [← J.formDualLefschetz_zero_apply β ![], J.formDualLefschetz_eq_sum b]
  simp

/-! ### The commutator `[Λ, L]` and pointwise hard Lefschetz -/

variable {J} (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
include hJ

/-- **`[Λ, L] = (n - k) Id` on `k`-forms** for `k ≥ 2`, where `dim V = 2n`: for a `(k + 2)`-form
`α`, `Λ (L α) - L (Λ α) = (n - (k + 2)) α`. -/
theorem formDualLefschetz_formLefschetz_sub_formLefschetz_formDualLefschetz (k : ℕ)
    (α : V [⋀^Fin (k + 2)]→L[ℝ] ℝ) :
    J.formDualLefschetz (k + 2) (J.formLefschetz (k + 2) α) -
        J.formLefschetz k (J.formDualLefschetz k α) =
      ((finrank ℝ V : ℝ) / 2 - (k + 2)) • α := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V (k + 2)).surjective α
  simp only [formLefschetz_alternatingFormEquiv, formDualLefschetz_alternatingFormEquiv]
  rw [← map_sub, dualLefschetz_lefschetz_sub_lefschetz_dualLefschetz hJ, map_smul]

/-- **`Λ L = (n - k) Id` on `k`-forms** for `k < 2`, where `dim V = 2n`: in these degrees `Λ`
vanishes, so the commutator `[Λ, L]` is `Λ L`. -/
theorem formDualLefschetz_formLefschetz_of_lt_two {k : ℕ} (hk : k < 2)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    J.formDualLefschetz k (J.formLefschetz k α) = ((finrank ℝ V : ℝ) / 2 - k) • α := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V k).surjective α
  rw [formLefschetz_alternatingFormEquiv, formDualLefschetz_alternatingFormEquiv,
    dualLefschetz_lefschetz_of_lt_two hJ hk, map_smul]

/-- **`Lʲ` is injective on `k`-forms for `k + j ≤ n`**, the complex dimension. -/
theorem formLefschetzPow_injective {j k : ℕ} (h : k + j ≤ J.complexFinrank) :
    Function.Injective (J.formLefschetzPow j k) := by
  rw [coe_formLefschetzPow]
  exact (alternatingFormEquiv V (k + 2 * j)).injective.comp
    ((lefschetzPow_injective hJ h).comp (alternatingFormEquiv V k).symm.injective)

/-- **`L` is injective on `k`-forms for `k < n`**, the complex dimension. -/
theorem formLefschetz_injective {k : ℕ} (h : k + 1 ≤ J.complexFinrank) :
    Function.Injective (J.formLefschetz k) := by
  rw [coe_formLefschetz]
  exact (alternatingFormEquiv V (k + 2)).injective.comp
    ((lefschetz_injective hJ h).comp (alternatingFormEquiv V k).symm.injective)

/-- **Pointwise hard Lefschetz on forms.** For `k + j = n`, the complex dimension, the power
`Lʲ = · ∧ ωʲ` is a linear isomorphism from `k`-forms onto `(k + 2j)`-forms, that is onto
`(2n - k)`-forms. -/
theorem formLefschetzPow_bijective {j k : ℕ} (h : k + j = J.complexFinrank) :
    Function.Bijective (J.formLefschetzPow j k) := by
  rw [coe_formLefschetzPow]
  exact (alternatingFormEquiv V (k + 2 * j)).bijective.comp
    ((lefschetzPow_bijective hJ h).comp (alternatingFormEquiv V k).symm.bijective)

omit hJ

/-! ### Primitive forms and the Lefschetz decomposition -/

variable (J) in
/-- The **primitive `k`-forms**: the forms of the primitive `k`-vectors
`TauCeti.AlmostComplexStructure.primitive`, that is the kernel of `L^(n+1-k)` on `k`-forms
(`TauCeti.AlmostComplexStructure.mem_formPrimitive_iff`), with `n` the complex dimension and
truncated subtraction. In degrees `k ≥ 2` they are the forms killed by `Λ`
(`TauCeti.AlmostComplexStructure.mem_formPrimitive_add_two_iff`). -/
def formPrimitive (k : ℕ) : Submodule ℝ (V [⋀^Fin k]→L[ℝ] ℝ) :=
  (J.primitive k).map (alternatingFormEquiv V k).toLinearMap

/-- The form of a `k`-vector is primitive exactly when the `k`-vector is. -/
@[simp]
theorem alternatingFormEquiv_mem_formPrimitive_iff {k : ℕ} {x : ⋀[ℝ]^k V} :
    alternatingFormEquiv V k x ∈ J.formPrimitive k ↔ x ∈ J.primitive k :=
  by simp [formPrimitive, Submodule.mem_map_equiv]

/-- **A `k`-form is primitive exactly when `L^(n+1-k)` kills it**: `α ∧ ω^(n+1-k) = 0`. -/
theorem mem_formPrimitive_iff {k : ℕ} {α : V [⋀^Fin k]→L[ℝ] ℝ} :
    α ∈ J.formPrimitive k ↔ J.formLefschetzPow (J.complexFinrank + 1 - k) k α = 0 := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V k).surjective α
  rw [alternatingFormEquiv_mem_formPrimitive_iff, mem_primitive_iff,
    formLefschetzPow_alternatingFormEquiv, LinearEquiv.map_eq_zero_iff]

/-- **There are no nonzero primitive `k`-forms in degrees `k > n`**, the complex dimension. -/
theorem formPrimitive_eq_bot {k : ℕ} (hk : J.complexFinrank < k) : J.formPrimitive k = ⊥ := by
  simp [formPrimitive, primitive_eq_bot hk]

/-- **Every `k`-form of degree `k < 2` is primitive.** -/
theorem formPrimitive_eq_top_of_lt_two {k : ℕ} (hk : k < 2) : J.formPrimitive k = ⊤ := by
  simp [formPrimitive, primitive_eq_top_of_lt_two hk, Submodule.map_top]

include hJ in
/-- **A `(k + 2)`-form is primitive exactly when `Λ` kills it.** -/
theorem mem_formPrimitive_add_two_iff {k : ℕ} {α : V [⋀^Fin (k + 2)]→L[ℝ] ℝ} :
    α ∈ J.formPrimitive (k + 2) ↔ J.formDualLefschetz k α = 0 := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V (k + 2)).surjective α
  simp [mem_primitive_add_two_iff hJ]

variable (J) in
/-- The **Lefschetz summand** `Lⁱ Pᵏ⁻²ⁱ` of the `k`-forms: the forms `p ∧ ωⁱ` with `p` a primitive
`(k - 2i)`-form, transported from `TauCeti.AlmostComplexStructure.lefschetzSummand`. -/
def formLefschetzSummand (k i : ℕ) : Submodule ℝ (V [⋀^Fin k]→L[ℝ] ℝ) :=
  (J.lefschetzSummand k i).map (alternatingFormEquiv V k).toLinearMap

/-- A `(j + 2i)`-form lies in the Lefschetz summand `Lⁱ Pʲ` exactly when it is `Lⁱ p = p ∧ ωⁱ` for
a primitive `j`-form `p`. -/
theorem mem_formLefschetzSummand_add_iff {i j : ℕ} {α : V [⋀^Fin (j + 2 * i)]→L[ℝ] ℝ} :
    α ∈ J.formLefschetzSummand (j + 2 * i) i ↔
      ∃ p ∈ J.formPrimitive j, J.formLefschetzPow i j p = α := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V (j + 2 * i)).surjective α
  simp only [formLefschetzSummand, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
    mem_lefschetzSummand_add_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨alternatingFormEquiv V j p, by simpa using hp, by simp⟩
  · rintro ⟨q, hq, hqx⟩
    obtain ⟨p, rfl⟩ := (alternatingFormEquiv V j).surjective q
    exact ⟨p, by simpa using hq,
      (alternatingFormEquiv V (j + 2 * i)).injective (by simpa using hqx)⟩

/-- `Lⁱ` maps a primitive `j`-form into the Lefschetz summand `Lⁱ Pʲ` of the `(j + 2i)`-forms. -/
theorem formLefschetzPow_mem_formLefschetzSummand {i j : ℕ} {p : V [⋀^Fin j]→L[ℝ] ℝ}
    (hp : p ∈ J.formPrimitive j) :
    J.formLefschetzPow i j p ∈ J.formLefschetzSummand (j + 2 * i) i :=
  mem_formLefschetzSummand_add_iff.mpr ⟨p, hp, rfl⟩

/-- The summand `Lⁱ Pᵏ⁻²ⁱ` of the `k`-forms is zero when `2i > k`. -/
theorem formLefschetzSummand_eq_bot {k i : ℕ} (h : k < 2 * i) : J.formLefschetzSummand k i = ⊥ := by
  simp [formLefschetzSummand, lefschetzSummand_eq_bot h]

/-- The summand `L⁰ Pᵏ` is the space of primitive `k`-forms. -/
@[simp]
theorem formLefschetzSummand_zero (k : ℕ) : J.formLefschetzSummand k 0 = J.formPrimitive k := by
  simp [formLefschetzSummand, formPrimitive]

include hJ in
/-- **The Lefschetz summands of the `k`-forms are pairwise orthogonal** for the inner product of
forms. -/
theorem alternatingFormInner_eq_zero_of_mem_formLefschetzSummand {k i i' : ℕ} (h : i ≠ i')
    {α β : V [⋀^Fin k]→L[ℝ] ℝ} (hα : α ∈ J.formLefschetzSummand k i)
    (hβ : β ∈ J.formLefschetzSummand k i') : alternatingFormInner V k α β = 0 := by
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hα
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hβ
  rw [LinearEquiv.coe_toLinearMap, alternatingFormInner_alternatingFormEquiv]
  exact (isOrtho_lefschetzSummand hJ h).inner_eq hx hy

include hJ in
/-- **The Lefschetz decomposition of alternating forms** `Λᵏ = ⨁ᵢ Lⁱ Pᵏ⁻²ⁱ`: every `k`-form is
uniquely a sum `∑ᵢ pᵢ ∧ ωⁱ` of forms of the Lefschetz summands, which are moreover pairwise
orthogonal
(`TauCeti.AlmostComplexStructure.alternatingFormInner_eq_zero_of_mem_formLefschetzSummand`). -/
theorem isInternal_formLefschetzSummand (k : ℕ) :
    DirectSum.IsInternal (J.formLefschetzSummand k) :=
  (isInternal_lefschetzSummand hJ k).map_linearEquiv (alternatingFormEquiv V k)

end TauCeti.AlmostComplexStructure
