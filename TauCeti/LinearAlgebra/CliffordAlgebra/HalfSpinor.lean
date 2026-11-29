/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.LinearAlgebra.CliffordAlgebra.Chirality
public import TauCeti.LinearAlgebra.CliffordAlgebra.Hermitian.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic
-- Private: the orthogonal vector, two-vector commutator, even relation, conjugation and adjugate
-- facts are proof-only.
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Conjugation
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthonormalBasis
import TauCeti.LinearAlgebra.Eigenspace.Involution
import TauCeti.LinearAlgebra.End.Adjugate

/-!
# Clifford multiplication and the even action on the half-spinors of an oriented four-space

Let `V` be an oriented real inner product space of dimension four, `Q v = -‖v‖²`, and let `W` be
a finite-dimensional complex vector space with a real algebra map
`ρ : CliffordAlgebra Q → End_ℂ W`; write `c(v) = ρ (ι Q v)`. The chirality element `Γ`
(`CliffordAlgebra.chirality`) splits `W` into its `±1` eigenspaces `W⁺` and `W⁻`.

This file proves the facts about `Γ` and the generators that the linearized Seiberg–Witten
equations use; they hold for every such Clifford module. Each generator `c(v)` exchanges the two
eigenspaces, and is injective for `v ≠ 0` since `c(v)² = -‖v‖²`, so the eigenspaces have the same
dimension. The main result: for a nonzero
`ψ` in one eigenspace, Clifford multiplication `v ↦ c(v) ψ` is a real-linear isomorphism of `V`
onto the other eigenspace when the eigenspaces have complex dimension two. It is injective
because `c(v) ψ = 0` forces `‖v‖² ψ = 0`, and both sides have real dimension four.

When `W` is moreover a Hermitian Clifford module, that is, a complex inner product space on which
the generators act skew-adjointly, `c(v)* = -c(v)`, the chirality `Γ` acts self-adjointly. On a
complex inner product space, for a nonzero `ψ` in a two-dimensional eigenspace, a spinor `χ` of
the opposite eigenspace with `Re ⟪c(v) ψ, χ⟫ = 0` for every `v` vanishes. This is the pointwise
step of the unique-continuation argument for the cokernel of the linearized Seiberg–Witten map:
the variations `a ↦ c(a) ψ` of the Dirac term force such a cokernel element to vanish at every
point where `ψ ≠ 0`.

The eigenspaces are stated for an arbitrary eigenvalue `ε`: `c(v)` maps the `ε`-eigenspace to
the `-ε`-eigenspace, and the case `ε = 1` is `W⁺ → W⁻`.

Since `Γ` commutes with every even Clifford element, the even subalgebra acts on each eigenspace
`W^ε`. When `W^ε` has complex dimension two, Clifford conjugation `star` acts on it as the
adjugate: for an even element `x`, `ρ(x*) = tr(ρ x) - ρ x` on `W^ε`. This holds on the generators
`c(u) c(v)`, whose trace on `W^ε` is `-2 ⟪u, v⟫`, and propagates because both sides reverse
products. Consequently `ρ(x* x) = det(ρ x)` on `W^ε`.

## Main definitions

* `CliffordAlgebra.cliffordMulEquiv`: for a nonzero `ψ` in a two-dimensional eigenspace of
  `Γ`, the real-linear isomorphism `v ↦ c(v) ψ` from `V` onto the opposite eigenspace.
* `CliffordAlgebra.evenHalfSpinAction o ρ ε`: the even Clifford subalgebra acting on the
  `ε`-eigenspace of `Γ`.
* `CliffordAlgebra.halfSpinCliffordMul o ρ ε`: Clifford multiplication `v ↦ c(v)` from the
  `ε`-eigenspace of `Γ` to the `-ε`-eigenspace, the odd Clifford action `W^± → W^∓`.
* `CliffordAlgebra.halfSpinCliffordMulEquiv`: for `Q v ≠ 0`, the complex-linear equivalence
  between opposite chirality spaces, with inverse `c(v) / Q(v)`.

## Main results

* `CliffordAlgebra.isSelfAdjoint_map_chirality`: `Γ* = Γ`.
* `CliffordAlgebra.trace_evenHalfSpinAction_ι_bilin`: `tr (c(u) c(v)) = -⟪u, v⟫ dim W^ε`.
* `CliffordAlgebra.evenHalfSpinAction_reverseEven`: in complex dimension two, Clifford
  conjugation (on the even subalgebra, `CliffordAlgebra.reverseEven`) acts on `W^ε` as the
  adjugate, and `CliffordAlgebra.evenHalfSpinAction_reverseEven_mul_self`: `x* x` acts by
  `det (ρ x)`; `CliffordAlgebra.map_star_apply_of_mem_even` and
  `CliffordAlgebra.map_star_mul_self_apply_of_mem_even` state both on vectors.
* `CliffordAlgebra.map_ι_apply_mem_eigenspace_chirality_neg`: `c(v)` maps the `ε`-eigenspace of
  `Γ` into the `-ε`-eigenspace.
* `CliffordAlgebra.norm_halfSpinCliffordMul`: `‖halfSpinCliffordMul o ρ ε v ψ‖ = ‖v‖ * ‖ψ‖`
  when `Q v = -‖v‖²` and generators are skew-adjoint.
* `Orientation.ι_apply_bivectorExterior_apply_of_hodgeStar_eq_self`:
  `c(v) c₂(β) ψ = -2 c(v ⌟ β) ψ` for a positive half-spinor `ψ` and a self-dual `β`, where
  `v ⌟ β` is `TauCeti.twoVectorContraction β v`.
* `CliffordAlgebra.finrank_eigenspace_chirality_neg`: the two eigenspaces have the same
  dimension.
* `CliffordAlgebra.exists_ne_zero_eigenspace_chirality`: every nontrivial complex Clifford module
  has a nonzero vector in the `ε`-eigenspace of `Γ` for `ε ^ 2 = 1`.
* `CliffordAlgebra.eq_zero_of_forall_re_inner_map_ι_apply_eq_zero`: if
  `Re ⟪c(v) ψ, χ⟫ = 0` for all `v`, with `ψ ≠ 0` in a two-dimensional `ε`-eigenspace and `χ` in
  the opposite eigenspace, then `χ = 0`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §5.
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Chapter I, §5.
-/

public section

noncomputable section

namespace CliffordAlgebra

open Module Module.End
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4))

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ 3

/-- The chirality element acts self-adjointly on a Hermitian Clifford module: `Γ* = Γ`. -/
theorem isSelfAdjoint_map_chirality {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) :
    IsSelfAdjoint (ρ (chirality Q o)) := by
  rw [LinearMap.isSelfAdjoint_iff', adjoint_map_eq_map_star hρ, star_def, involute_chirality,
    reverse_chirality]

section EvenAction

open scoped RealInnerProductSpace

variable {W : Type*} [AddCommGroup W] [Module ℂ W] (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (ε : ℂ)

/-- Even Clifford elements preserve every eigenspace of `Γ`. -/
theorem mapsTo_eigenspace_chirality_of_mem_even {x : CliffordAlgebra Q} (hx : x ∈ even Q) :
    Set.MapsTo (ρ x) (eigenspace (ρ (chirality Q o)) ε) (eigenspace (ρ (chirality Q o)) ε) :=
  fun _ hψ ↦ mapsTo_genEigenspace_of_comm ((commute_chirality_of_mem_even o hx).map ρ) ε 1 hψ

/-- **The even Clifford subalgebra acting on an eigenspace of `Γ`**: an even element `x` acts
on the `ε`-eigenspace `W^ε` by the restriction of `ρ x`. For `ε = ±1` this is the action on the
half-spinors `W^±`. -/
def evenHalfSpinAction : even Q →ₐ[ℝ] Module.End ℂ (eigenspace (ρ (chirality Q o)) ε) where
  toFun x := (ρ x).restrict fun _ hψ ↦ mapsTo_eigenspace_chirality_of_mem_even o ρ ε x.property hψ
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp
  commutes' r := by ext; simp [Algebra.algebraMap_eq_smul_one]

/-- `evenHalfSpinAction` is the restriction of the Clifford action. -/
@[simp]
theorem coe_evenHalfSpinAction_apply (x : even Q) (ψ : eigenspace (ρ (chirality Q o)) ε) :
    (evenHalfSpinAction o ρ ε x ψ : W) = ρ x ψ :=
  (rfl)

variable (hQ : ∀ v, Q v = -‖v‖ ^ 2)
include hQ

omit hQ in
/-- Real scalars pull out of the trace of the even action. -/
private theorem trace_evenHalfSpinAction_smul (r : ℝ) (x : even Q) :
    LinearMap.trace ℂ _ (evenHalfSpinAction o ρ ε (r • x)) =
      r * LinearMap.trace ℂ _ (evenHalfSpinAction o ρ ε x) := by
  simp [← Complex.coe_smul]

/-- The trace of `c(u) c(v)` on an eigenspace of `Γ` is symmetric in `u` and `v`: writing
`Q e c(u) c(v) = (c(u) c(e)) (c(e) c(v))` for a vector `e` orthogonal to `u` and `v`, cyclicity of
the trace exchanges the two factors, and `e` anticommutes past `u` and `v`. -/
private theorem trace_evenHalfSpinAction_ι_bilin_comm (u v : V) :
    LinearMap.trace ℂ _ (evenHalfSpinAction o ρ ε ((even.ι Q).bilin u v)) =
      LinearMap.trace ℂ _ (evenHalfSpinAction o ρ ε ((even.ι Q).bilin v u)) := by
  -- In dimension four, `u` and `v` have a common nonzero orthogonal vector `e`.
  classical
  obtain ⟨e, he₀, he⟩ := TauCeti.exists_ne_zero_forall_inner_eq_zero_of_card_lt_finrank
    (𝕜 := ℝ) {u, v} (Finset.card_le_two.trans_lt (by rw [(Fact.out : finrank ℝ V = 4)]; norm_num))
  have hue : ⟪u, e⟫ = 0 := he u (by simp)
  have hve : ⟪v, e⟫ = 0 := he v (by simp)
  have hQe : Q e ≠ 0 := by simpa [hQ] using he₀
  have hswap : ∀ a, ⟪a, e⟫ = 0 → (even.ι Q).bilin e a = -(even.ι Q).bilin a e := fun a ha ↦
    Subtype.ext (ι_mul_ι_comm_of_isOrtho
      ((QuadraticMap.isOrtho_iff_inner_eq_zero hQ).2 (by rwa [real_inner_comm])))
  -- `(c(u) c(e)) (c(e) c(v)) = Q e c(u) c(v)` and `(c(e) c(v)) (c(u) c(e)) = Q e c(v) c(u)`.
  have h₁ := (even.ι Q).contract_mid u e v
  have h₂ := (even.ι Q).contract_mid v e u
  rw [← neg_neg ((even.ι Q).bilin v e), ← hswap v hve, ← neg_neg ((even.ι Q).bilin e u),
    hswap u hue, neg_neg, neg_mul_neg] at h₂
  have h := LinearMap.trace_mul_comm ℂ (evenHalfSpinAction o ρ ε ((even.ι Q).bilin u e))
    (evenHalfSpinAction o ρ ε ((even.ι Q).bilin e v))
  rw [← map_mul, ← map_mul, h₁, h₂, trace_evenHalfSpinAction_smul,
    trace_evenHalfSpinAction_smul] at h
  exact mul_left_cancel₀ (by exact_mod_cast hQe) h

/-- **The trace of `c(u) c(v)` on an eigenspace of `Γ`** is `-⟪u, v⟫` times its dimension. -/
theorem trace_evenHalfSpinAction_ι_bilin (u v : V) :
    LinearMap.trace ℂ _ (evenHalfSpinAction o ρ ε ((even.ι Q).bilin u v)) =
      -⟪u, v⟫ * finrank ℂ (eigenspace (ρ (chirality Q o)) ε) := by
  -- If the eigenspace is infinite-dimensional, both sides are zero by convention.
  by_cases hfin : FiniteDimensional ℂ (eigenspace (ρ (chirality Q o)) ε)
  swap
  · have hb : ¬∃ s : Finset (eigenspace (ρ (chirality Q o)) ε), Nonempty (Basis s ℂ _) :=
      fun ⟨_, ⟨b⟩⟩ ↦ hfin (Module.Finite.of_basis b)
    simp [LinearMap.trace, hb, Module.finrank_of_not_finite hfin]
  -- By symmetry, twice the trace is the trace of `c(u) c(v) + c(v) c(u) = -2 ⟪u, v⟫`.
  have h := congrArg (fun x ↦ LinearMap.trace ℂ _ (evenHalfSpinAction o ρ ε x))
    (even_ι_bilin_add_swap_eq_neg_two_inner hQ u v)
  rw [map_add, map_add, ← trace_evenHalfSpinAction_ι_bilin_comm o ρ ε hQ u v, AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, map_smul, LinearMap.trace_one,
    smul_eq_mul] at h
  push_cast at h
  linear_combination h / 2

/-- In complex dimension two, `c(v) c(u)` acts on an eigenspace of `Γ` as the adjugate
`tr T - T` of the action `T` of `c(u) c(v)`. -/
private theorem evenHalfSpinAction_ι_bilin_swap
    (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2) (u v : V) :
    evenHalfSpinAction o ρ ε ((even.ι Q).bilin v u) =
      LinearMap.trace ℂ _ (evenHalfSpinAction o ρ ε ((even.ι Q).bilin u v)) • 1 -
        evenHalfSpinAction o ρ ε ((even.ι Q).bilin u v) := by
  have : FiniteDimensional ℂ (eigenspace (ρ (chirality Q o)) ε) :=
    Module.finite_of_finrank_eq_succ h₂
  rw [trace_evenHalfSpinAction_ι_bilin o ρ ε hQ, h₂, eq_sub_iff_add_eq', ← map_add,
    even_ι_bilin_add_swap_eq_neg_two_inner hQ, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
    ← Complex.coe_smul]
  push_cast
  ring_nf

/-- **Clifford conjugation acts as the adjugate** on an eigenspace `W^ε` of `Γ` of complex
dimension two: for an even element `x`, `ρ(x*) = tr (ρ x) - ρ x` on `W^ε`, where on the even
subalgebra Clifford conjugation is the reversal `CliffordAlgebra.reverseEven`. Both sides reverse
products, and they agree on the generators. -/
theorem evenHalfSpinAction_reverseEven
    (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2) (x : even Q) :
    evenHalfSpinAction o ρ ε (reverseEven Q x) =
      LinearMap.trace ℂ _ (evenHalfSpinAction o ρ ε x) • 1 - evenHalfSpinAction o ρ ε x := by
  have : FiniteDimensional ℂ (eigenspace (ρ (chirality Q o)) ε) :=
    Module.finite_of_finrank_eq_succ h₂
  rcases x with ⟨x, hx⟩
  induction x, hx using even_induction with
  | algebraMap r =>
    -- Dependent even induction exposes the algebra element and its membership proof separately.
    change evenHalfSpinAction o ρ ε (reverseEven Q (algebraMap ℝ (even Q) r)) =
      LinearMap.trace ℂ _ (evenHalfSpinAction o ρ ε (algebraMap ℝ (even Q) r)) • 1 -
        evenHalfSpinAction o ρ ε (algebraMap ℝ (even Q) r)
    rw [reverseEven_algebraMap, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      ← Complex.coe_smul, map_smul, LinearMap.trace_one, h₂, smul_eq_mul, Nat.cast_ofNat]
    module
  | add x y hx hy ihx ihy =>
    have h : (⟨x + y, Submodule.add_mem _ hx hy⟩ : even Q) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [h, map_add, map_add, ihx, ihy, map_add, map_add, add_smul]
    abel
  | ι_mul_ι_mul m₁ m₂ x hx ih =>
    -- `(c(m₁) c(m₂) x)* = x* (c(m₂) c(m₁))`, and the adjugate reverses products.
    have h : (⟨ι Q m₁ * ι Q m₂ * x, (Subalgebra.mul_mem _
        (ι_mul_ι_mem_evenOdd_zero Q m₁ m₂) hx)⟩ :
          even Q) = (even.ι Q).bilin m₁ m₂ * ⟨x, hx⟩ :=
      Subtype.ext (by rw [Subalgebra.coe_mul, coe_even_ι_bilin])
    rw [h, reverseEven_mul, reverseEven_ι, map_mul, map_mul, ih,
      evenHalfSpinAction_ι_bilin_swap o ρ ε hQ h₂,
      LinearMap.trace_mul_smul_one_sub_mul_of_finrank_eq_two h₂]

/-- Clifford conjugation acts as the adjugate on an eigenspace `W^ε` of `Γ` of complex dimension
two, pointwise: for an even element `x` and `ψ ∈ W^ε`, `ρ(x*) ψ = tr (ρ x) ψ - ρ x ψ`, where the
trace is that of `ρ x` on `W^ε`. -/
theorem map_star_apply_of_mem_even (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2)
    {x : CliffordAlgebra Q} (hx : x ∈ even Q) (ψ : eigenspace (ρ (chirality Q o)) ε) :
    ρ (star x) ψ = LinearMap.trace ℂ _ (evenHalfSpinAction o ρ ε ⟨x, hx⟩) • (ψ : W) - ρ x ψ := by
  rw [← reverse_eq_star_of_mem_even ⟨x, hx⟩]
  simpa using congrArg (fun T ↦ (T ψ : W)) (evenHalfSpinAction_reverseEven o ρ ε hQ h₂ ⟨x, hx⟩)

/-- **The Clifford norm acts by the determinant** on an eigenspace `W^ε` of `Γ` of complex
dimension two: for an even element `x`, `x* x` acts on `W^ε` as `det (ρ x)`. -/
theorem evenHalfSpinAction_reverseEven_mul_self
    (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2) (x : even Q) :
    evenHalfSpinAction o ρ ε (reverseEven Q x * x) =
      LinearMap.det (evenHalfSpinAction o ρ ε x) • 1 := by
  rw [← LinearMap.trace_smul_one_sub_mul_self_of_finrank_eq_two h₂,
    ← evenHalfSpinAction_reverseEven o ρ ε hQ h₂, ← map_mul]

/-- The Clifford norm acts by the determinant on an eigenspace `W^ε` of `Γ` of complex dimension
two, pointwise: for an even element `x` and `ψ ∈ W^ε`, `ρ(x* x) ψ = det (ρ x) ψ`. -/
theorem map_star_mul_self_apply_of_mem_even
    (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2) {x : CliffordAlgebra Q}
    (hx : x ∈ even Q) (ψ : eigenspace (ρ (chirality Q o)) ε) :
    ρ (star x * x) ψ = LinearMap.det (evenHalfSpinAction o ρ ε ⟨x, hx⟩) • (ψ : W) := by
  rw [← reverse_eq_star_of_mem_even ⟨x, hx⟩]
  simpa using congrArg (fun T ↦ (T ψ : W))
    (evenHalfSpinAction_reverseEven_mul_self o ρ ε hQ h₂ ⟨x, hx⟩)

end EvenAction

variable (hQ : ∀ v, Q v = -‖v‖ ^ 2)
include hQ

section Module

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}

omit hQ in
/-- Clifford multiplication exchanges the eigenspaces of `Γ`: `c(v)` maps the `ε`-eigenspace into
the `-ε`-eigenspace. In particular it maps `W⁺` to `W⁻` and `W⁻` to `W⁺`. -/
theorem map_ι_apply_mem_eigenspace_chirality_neg {ε : ℂ} {ψ : W}
    (hψ : ψ ∈ eigenspace (ρ (chirality Q o)) ε) (v : V) :
    ρ (ι Q v) ψ ∈ eigenspace (ρ (chirality Q o)) (-ε) := by
  rw [mem_eigenspace_iff] at hψ ⊢
  rw [← mul_apply_eq_comp, ← map_mul, chirality_mul_ι o, map_neg, map_mul,
    LinearMap.neg_apply, mul_apply_eq_comp, hψ, map_smul, neg_smul]

omit hQ in
/-- Two Clifford multiplications preserve each eigenspace of chirality. -/
theorem map_ι_apply_map_ι_apply_mem_eigenspace_chirality {ε : ℂ} {ψ : W}
    (hψ : ψ ∈ eigenspace (ρ (chirality Q o)) ε) (v w : V) :
    ρ (ι Q v) (ρ (ι Q w) ψ) ∈ eigenspace (ρ (chirality Q o)) ε := by
  simpa only [neg_neg] using
    map_ι_apply_mem_eigenspace_chirality_neg o (map_ι_apply_mem_eigenspace_chirality_neg o hψ w) v

variable (ρ) in
omit hQ in
/-- **Clifford multiplication between the eigenspaces of `Γ`**: `c(v)` restricted to the
`ε`-eigenspace, as a complex-linear map to the `-ε`-eigenspace, depending real-linearly on `v`.
For `ε = 1` this is the odd Clifford action `W⁺ → W⁻`, and for `ε = -1` it is `W⁻ → W⁺`. -/
def halfSpinCliffordMul (ε : ℂ) :
    V →ₗ[ℝ] eigenspace (ρ (chirality Q o)) ε →ₗ[ℂ] eigenspace (ρ (chirality Q o)) (-ε) where
  toFun v := (ρ (ι Q v)).restrict fun _ hψ ↦ map_ι_apply_mem_eigenspace_chirality_neg o hψ v
  map_add' v w := by ext; simp
  map_smul' r v := by ext; simp

omit hQ in
/-- `halfSpinCliffordMul` is the restriction of Clifford multiplication. -/
@[simp]
theorem coe_halfSpinCliffordMul_apply_apply (ε : ℂ) (v : V)
    (ψ : eigenspace (ρ (chirality Q o)) ε) :
    (halfSpinCliffordMul o ρ ε v ψ : W) = ρ (ι Q v) ψ :=
  (rfl)

/-- For the negative-definite form `Q v = -‖v‖²` and skew-adjoint generators, chiral Clifford
multiplication scales norms by `‖v‖`: `‖halfSpinCliffordMul o ρ ε v ψ‖ = ‖v‖ * ‖ψ‖`. -/
theorem norm_halfSpinCliffordMul {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
    (hρ : ∀ w, LinearMap.adjoint (ρ (ι Q w)) = -ρ (ι Q w)) (ε : ℂ) (v : V)
    (ψ : eigenspace (ρ (chirality Q o)) ε) :
    ‖halfSpinCliffordMul o ρ ε v ψ‖ = ‖v‖ * ‖ψ‖ := by
  rw [← Submodule.norm_coe, coe_halfSpinCliffordMul_apply_apply, norm_map_ι_apply hQ hρ,
    Submodule.norm_coe]

/-- **Clifford multiplication by a vector after a self-dual two-form**: on a positive half-spinor
`ψ`, `c(v) c₂(β) ψ = -2 c(v ⌟ β) ψ` for self-dual `β`. Indeed `c(v) ψ` is a negative half-spinor,
which the self-dual `β` annihilates, and `⁅c₂(β), c(v)⁆ = 2 c(v ⌟ β)`
(`TauCeti.bivectorExterior_lie_ι_of_eq_neg_norm_sq`). -/
theorem _root_.Orientation.ι_apply_bivectorExterior_apply_of_hodgeStar_eq_self
    (hkl : 2 + 2 = finrank ℝ V) {β : ⋀[ℝ]^2 V} (hβ : o.hodgeStar hkl β = β)
    (ψ : positiveHalfSpinors o ρ) (v : V) :
    ρ (ι Q v) (ρ (bivectorExterior Q β) ψ) =
      (-2 : ℂ) • ρ (ι Q (TauCeti.twoVectorContraction β v)) ψ := by
  -- `c(v) ψ` is a negative half-spinor.
  have hneg : ρ (chirality Q o) (ρ (ι Q v) ψ) = -ρ (ι Q v) ψ := by
    simpa using map_ι_apply_mem_eigenspace_chirality_neg o (ε := 1)
      (by simpa using mem_positiveHalfSpinors.1 ψ.property) v
  -- The self-dual form `β` annihilates it, for the Clifford action on `W` through `ρ`.
  have hzero : ρ (bivectorExterior Q β) (ρ (ι Q v) ψ) = 0 :=
    letI := Module.compHom W ρ.toRingHom
    bivectorExterior_smul_eq_zero_of_hodgeStar_eq_self o hQ hkl hβ hneg
  have h := congrArg (fun a ↦ ρ a ψ) (TauCeti.bivectorExterior_lie_ι_of_eq_neg_norm_sq hQ β v)
  simp only [Ring.lie_def, map_sub, map_mul, LinearMap.sub_apply, mul_apply_eq_comp, hzero,
    map_smul, LinearMap.smul_apply] at h
  linear_combination (norm := module) -h

section ChiralEquiv

omit hQ
variable (ρ) (ε : ℂ)

/-- Clifford multiplication by a nonisotropic vector, as an equivalence between opposite
chirality spaces. The inverse is Clifford multiplication divided by `Q v`. -/
def halfSpinCliffordMulEquiv {v : V} (hv : Q v ≠ 0) :
    eigenspace (ρ (chirality Q o)) ε ≃ₗ[ℂ] eigenspace (ρ (chirality Q o)) (-ε) where
  toLinearMap := halfSpinCliffordMul o ρ ε v
  invFun χ := ⟨((Q v : ℂ)⁻¹) • ρ (ι Q v) χ, by
    apply Submodule.smul_mem
    simpa only [neg_neg] using map_ι_apply_mem_eigenspace_chirality_neg o χ.property v⟩
  left_inv ψ := by
    apply Subtype.ext
    simp only [LinearMap.toFun_eq_coe, coe_halfSpinCliffordMul_apply_apply,
      map_ι_apply_map_ι_apply, smul_smul]
    rw [inv_mul_cancel₀ (by exact_mod_cast hv), one_smul]
  right_inv χ := by
    apply Subtype.ext
    simp only [LinearMap.toFun_eq_coe, coe_halfSpinCliffordMul_apply_apply,
      map_smul, map_ι_apply_map_ι_apply, smul_smul]
    rw [inv_mul_cancel₀ (by exact_mod_cast hv), one_smul]

/-- The chiral equivalence has the original Clifford multiplication as its forward map. -/
@[simp]
theorem halfSpinCliffordMulEquiv_toLinearMap {v : V} (hv : Q v ≠ 0) :
    (halfSpinCliffordMulEquiv o ρ ε hv).toLinearMap = halfSpinCliffordMul o ρ ε v :=
  (rfl)

/-- The chiral equivalence acts by Clifford multiplication on the ambient module. -/
@[simp]
theorem coe_halfSpinCliffordMulEquiv_apply {v : V} (hv : Q v ≠ 0)
    (ψ : eigenspace (ρ (chirality Q o)) ε) :
    (halfSpinCliffordMulEquiv o ρ ε hv ψ : W) = ρ (ι Q v) ψ :=
  coe_halfSpinCliffordMul_apply_apply o (ρ := ρ) ε v ψ

/-- The inverse chiral symbol has opposite source and target and is `c(v) / Q(v)`. -/
@[simp]
theorem coe_halfSpinCliffordMulEquiv_symm_apply {v : V} (hv : Q v ≠ 0)
    (χ : eigenspace (ρ (chirality Q o)) (-ε)) :
    ((halfSpinCliffordMulEquiv o ρ ε hv).symm χ : W) =
      (Q v : ℂ)⁻¹ • ρ (ι Q v) χ :=
  (rfl)

/-- With the negative metric convention, the inverse chiral symbol is `-c(v) / ‖v‖²`. -/
theorem coe_halfSpinCliffordMulEquiv_symm_apply_of_neg_norm_sq
    (hQ : ∀ v, Q v = -‖v‖ ^ 2) {v : V} (hv : v ≠ 0)
    (χ : eigenspace (ρ (chirality Q o)) (-ε)) :
    ((halfSpinCliffordMulEquiv o ρ ε (v := v) (by simpa [hQ] using hv)).symm χ : W) =
      -((‖v‖ : ℂ) ^ 2)⁻¹ • ρ (ι Q v) χ := by
  simp [hQ]

end ChiralEquiv

variable (ρ) in
omit hQ in
/-- The two eigenspaces of `Γ` have the same dimension: `dim W⁻ = dim W⁺`. -/
theorem finrank_eigenspace_chirality_neg (ε : ℂ) :
    finrank ℂ (eigenspace (ρ (chirality Q o)) (-ε)) =
      finrank ℂ (eigenspace (ρ (chirality Q o)) ε) := by
  by_cases hQ₀ : ∀ v, Q v = 0
  · -- `Γ` squares to zero, so it has no nonzero eigenvalue and both eigenspaces vanish
    -- unless `ε = 0`.
    have hbot (δ : ℂ) (hδ : δ ≠ 0) : eigenspace (ρ (chirality Q o)) δ = ⊥ := by
      refine Submodule.eq_bot_iff _ |>.2 fun ψ hψ ↦ ?_
      have h := Module.End.mem_eigenspace_iff.1 hψ
      have h0 : ρ (chirality Q o * chirality Q o) ψ = 0 := by
        rw [chirality_mul_self_of_forall_eq_zero o hQ₀, map_zero, LinearMap.zero_apply]
      rw [map_mul, mul_apply_eq_comp, h, map_smul, h, smul_smul] at h0
      exact (smul_eq_zero.1 h0).resolve_left (mul_ne_zero hδ hδ)
    by_cases hε : ε = 0
    · rw [hε, neg_zero]
    · rw [hbot ε hε, hbot (-ε) (neg_ne_zero.2 hε)]
  · obtain ⟨v, hv⟩ := not_forall.1 hQ₀
    exact (halfSpinCliffordMulEquiv o ρ ε hv).finrank_eq.symm

variable (ρ) in
/-- **Every nontrivial complex Clifford module has a nonzero half-spinor** in the `ε`-eigenspace
of `Γ` for `ε = ±1` (`hε : ε ^ 2 = 1`), when `Q v = -‖v‖²`. -/
theorem exists_ne_zero_eigenspace_chirality [Nontrivial W] {ε : ℂ} (hε : ε ^ 2 = 1) :
    ∃ ψ : eigenspace (ρ (chirality Q o)) ε, (ψ : W) ≠ 0 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ V = 4)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hQv : Q v ≠ 0 := by simpa [hQ] using hv
  have hΓ : Function.Involutive (ρ (chirality Q o)) := by
    intro z
    rw [← mul_apply_eq_comp, ← map_mul, chirality_mul_self o hQ, map_one, one_apply_eq_self]
  rcases hasEigenvalue_or_neg_of_involutive hΓ (by simpa [sq] using hε) with h | h
  · obtain ⟨w, hw, hw₀⟩ := h.exists_hasEigenvector
    exact ⟨⟨w, hw⟩, hw₀⟩
  · obtain ⟨w, hw, hw₀⟩ := h.exists_hasEigenvector
    let e := halfSpinCliffordMulEquiv o ρ (-ε) hQv
    refine ⟨⟨(e ⟨w, hw⟩ : W), by simpa only [neg_neg] using (e ⟨w, hw⟩).property⟩, ?_⟩
    intro h0
    exact hw₀ (congrArg Subtype.val ((map_eq_zero_iff e e.injective).1 (Subtype.ext h0)))

variable [FiniteDimensional ℂ W]

/-- **Clifford multiplication by a nonzero spinor is a real isomorphism.** For a nonzero `ψ` in
the `ε`-eigenspace of `Γ`, when that eigenspace has complex dimension two, the real-linear map
`v ↦ c(v) ψ` is an isomorphism from `V` onto the `-ε`-eigenspace. For `ε = 1` this identifies
`V` with `W⁻`. -/
def cliffordMulEquiv {ε : ℂ} {ψ : W} (hψ : ψ ∈ eigenspace (ρ (chirality Q o)) ε) (hψ₀ : ψ ≠ 0)
    (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2) :
    V ≃ₗ[ℝ] eigenspace (ρ (chirality Q o)) (-ε) :=
  LinearMap.linearEquivOfInjective
    { toFun v := ⟨ρ (ι Q v) ψ, map_ι_apply_mem_eigenspace_chirality_neg o hψ v⟩
      map_add' v w := by ext; simp
      map_smul' r v := by ext; simp }
    (fun v w h ↦ map_ι_apply_left_injective ρ (fun v hv ↦ by simpa [hQ] using hv) hψ₀
      (congrArg Subtype.val h))
    (by rw [finrank_real_of_complex, finrank_eigenspace_chirality_neg o ρ, h₂,
      (Fact.out : finrank ℝ V = 4)])

/-- `cliffordMulEquiv` is Clifford multiplication: it sends `v` to `c(v) ψ`. -/
@[simp]
theorem coe_cliffordMulEquiv_apply {ε : ℂ} {ψ : W} (hψ : ψ ∈ eigenspace (ρ (chirality Q o)) ε)
    (hψ₀ : ψ ≠ 0) (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2) (v : V) :
    (cliffordMulEquiv o hQ hψ hψ₀ h₂ v : W) = ρ (ι Q v) ψ :=
  (rfl)

end Module

section Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W) (ε : ℂ)

omit hQ in
/-- Chiral Clifford multiplication depends continuously on the vector in the operator norm. -/
theorem continuous_halfSpinCliffordMul_toContinuousLinearMap :
    Continuous (fun v ↦ (halfSpinCliffordMul o ρ ε v).toContinuousLinearMap) := by
  -- Restrict the continuous complex scalar action to real scalars
  -- to apply finite-dimensional continuity.
  let : ContinuousSMul ℝ (eigenspace (ρ (chirality Q o)) ε →L[ℂ]
      eigenspace (ρ (chirality Q o)) (-ε)) := IsScalarTower.continuousSMul ℂ
  exact (((LinearMap.toContinuousLinearMap).restrictScalars ℝ).toLinearMap.comp
    (halfSpinCliffordMul o ρ ε)).continuous_of_finiteDimensional

end Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}

/-- If a spinor `χ` in the `-ε`-eigenspace of `Γ` is real-orthogonal to every Clifford multiple
`c(v) ψ` of a nonzero `ψ` in a two-dimensional `ε`-eigenspace, then `χ = 0`. For `ε = 1`: a
negative spinor with `Re ⟪c(v) ψ, χ⟫ = 0` for all `v` vanishes when the positive spinor `ψ` is
nonzero. -/
theorem eq_zero_of_forall_re_inner_map_ι_apply_eq_zero {ε : ℂ} {ψ χ : W}
    (hψ : ψ ∈ eigenspace (ρ (chirality Q o)) ε) (hψ₀ : ψ ≠ 0)
    (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2)
    (hχ : χ ∈ eigenspace (ρ (chirality Q o)) (-ε)) (h : ∀ v, (⟪ρ (ι Q v) ψ, χ⟫_ℂ).re = 0) :
    χ = 0 := by
  -- Write `χ = c(v) ψ` by surjectivity; then `‖χ‖² = Re ⟪χ, χ⟫ = 0`.
  set e := cliffordMulEquiv o hQ hψ hψ₀ h₂
  have hv := coe_cliffordMulEquiv_apply o hQ hψ hψ₀ h₂ (e.symm ⟨χ, hχ⟩)
  rw [LinearEquiv.apply_symm_apply] at hv
  have hχ₀ := h (e.symm ⟨χ, hχ⟩)
  rw [← hv, ← RCLike.re_to_complex, inner_self_eq_norm_sq] at hχ₀
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hχ₀)

end CliffordAlgebra
