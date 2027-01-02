/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.Algebra.Lie.Current.Vacuum.Hom
public import TauCeti.Algebra.Vertex.BetaGamma.VectorField
public import TauCeti.Algebra.Vertex.TensorProduct.Basic

/-!
# The operator product expansion of Wakimoto states

Let `M` be the beta-gamma system in finitely many pairs, whose functions are the polynomials
`O = R[x_i]` in the gamma variables of level zero (`TauCeti.BetaGamma.formalVertexAxioms`), and let
`B` be a formal vertex algebra on `W` with affine currents `j : 𝔟 → W`, for a form `Ψ` on `𝔟` at the
central value `b`. A free-field realization of Wakimoto type sends an element of a Lie algebra `L`
to the state

`D + ω + t ∈ M ⊗ W`

(`TauCeti.CurrentAlgebra.wakimotoState`) of a polynomial vector field `D`, a one-form `ω` and a
function `t ∈ O ⊗ 𝔟` with values in the currents of `B`. We compute all nonnegative products of two
such states:

* `(D + ω + t)₍₀₎ (E + η + u)` is the state of the vector field `[D, E]`, of the one-form
  `L_D η - L_E ω + d (ι_E ω) - tr (dJ_D · J_E) - b Ψ(dt, u)` and of the function
  `D u - E t + [t, u]`;
* `(D + ω + t)₍₁₎ (E + η + u)` is the function `ι_D η + ι_E ω - tr (J_D J_E) - b Ψ(t, u)`;
* the higher products vanish.

Here `J_D` is the Jacobian matrix of `D`. Hence the states `ρ x + φ x + c x` of a homomorphism `ρ`
from `L` to vector fields are affine currents of `L` as soon as the correction `c` satisfies the
Maurer--Cartan type equation `c [x, y] = ρ x (c y) - ρ y (c x) + [c x, c y]`, the one-form `φ`
trivializes the anomaly `tr (dJ · J) + b Ψ(dc, c)`, and the double pole is the constant
`-a Φ(x, y)` (`TauCeti.CurrentAlgebra.isAffineCurrentMap_wakimotoState`). Without the currents of
`B` the last two conditions are also necessary
(`TauCeti.CurrentAlgebra.isAffineCurrentMap_derivationState_add_oneFormState_iff`): the
uncorrected lift of `ρ` fails to be an affine current map exactly by the double contractions
`Derivation.doubleContractionForm` and `Derivation.doubleContraction`.

## Main definitions

* `TauCeti.CurrentAlgebra.couplingState`: the state of a function with values in currents.
* `TauCeti.CurrentAlgebra.couplingForm`: the one-form `Ψ(dt, u)`.
* `TauCeti.CurrentAlgebra.wakimotoState`: the state of a vector field, a one-form and a function
  with values in currents.

## Main results

* `TauCeti.CurrentAlgebra.ncoeff_zero_field_wakimotoState`,
  `TauCeti.CurrentAlgebra.ncoeff_one_field_wakimotoState`,
  `TauCeti.CurrentAlgebra.ncoeff_field_wakimotoState_of_two_le`: the products of these states.
* `TauCeti.CurrentAlgebra.ncoeff_one_field_wakimotoState_eq_smul_vacuum`: a constant double pole is
  a multiple of the vacuum.
* `TauCeti.CurrentAlgebra.isAffineCurrentMap_wakimotoState`: the criterion for affine currents.
* `TauCeti.CurrentAlgebra.isAffineCurrentMap_derivationState_add_oneFormState_iff`: the
  characterization of the one-forms correcting the lift of an action by vector fields.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press (2007),
  §5.5.2 and Theorem 5.6.8, for the anomaly of the big-cell action and its correction by a
  one-cochain, and Theorems 6.1.6 and 6.2.1, for the Wakimoto homomorphisms.
-/

public section

noncomputable section

open scoped VertexOperator TensorProduct
open MvPolynomial VertexOperator TauCeti.BetaGamma

namespace TauCeti.CurrentAlgebra

variable {ι R L 𝔟 W : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup W]
  [Module R W]

local notation "O" => MvPolynomial ι R
local notation "F" => MvPolynomial (ι × (ℕ ⊕ ℕ)) R
local notation "γ" => rename (R := R) (fun i : ι ↦ ((i, Sum.inr 0) : ι × (ℕ ⊕ ℕ)))
local notation "𝒟" => Derivation R (MvPolynomial ι R) (MvPolynomial ι R)
local notation "d" => KaehlerDifferential.D R (MvPolynomial ι R)
local notation "𝓛[" D "]" =>
  Derivation.kaehlerLieDeriv D (Derivation.D_apply_algebraMap_eq_zero D)

section Coupling

variable [AddCommGroup 𝔟] [Module R 𝔟]

/-- The state in `F ⊗ W` of a function on the space of the gamma variables with values in `𝔟`, for
states `j` of `W` indexed by `𝔟`: a pure tensor `p ⊗ x` gives `p(γ₀) ⊗ j x`. -/
def couplingState (j : 𝔟 →ₗ[R] W) : O ⊗[R] 𝔟 →ₗ[R] F ⊗[R] W :=
  TensorProduct.map (γ).toLinearMap j

/-- The state of a pure tensor. -/
@[simp]
theorem couplingState_tmul (j : 𝔟 →ₗ[R] W) (p : O) (x : 𝔟) :
    couplingState j (p ⊗ₜ[R] x) = γ p ⊗ₜ[R] j x := (rfl)

/-- The one-form `Ψ(dt, u)` of two functions `t` and `u` with values in `𝔟`, for a bilinear form `Ψ`
on `𝔟`: on pure tensors, `Ψ(d(p ⊗ x), q ⊗ y) = Ψ(x, y) q dp`. -/
def couplingForm (Ψ : LinearMap.BilinForm R 𝔟) :
    O ⊗[R] 𝔟 →ₗ[R] O ⊗[R] 𝔟 →ₗ[R] Ω[O⁄R] :=
  (LinearMap.BilinMap.tmul (A := R)
    (((LinearMap.lsmul O Ω[O⁄R]).restrictScalars₁₂ R R).flip ∘ₗ (d).toLinearMap) Ψ).compr₂
    (TensorProduct.rid R Ω[O⁄R]).toLinearMap

/-- The one-form `Ψ(dt, u)` on pure tensors. -/
@[simp]
theorem couplingForm_tmul (Ψ : LinearMap.BilinForm R 𝔟) (p q : O) (x y : 𝔟) :
    couplingForm Ψ (p ⊗ₜ[R] x) (q ⊗ₜ[R] y) = Ψ x y • q • d p := (rfl)

/-- The contraction of `Ψ(dt, u)` with a derivation `D` is the function `Ψ(D t, u)`. -/
theorem liftKaehlerDifferential_couplingForm (Ψ : LinearMap.BilinForm R 𝔟) (D : 𝒟)
    (t u : O ⊗[R] 𝔟) :
    D.liftKaehlerDifferential (couplingForm Ψ t u) =
      Ψ.baseChange O (D.toLinearMap.rTensor 𝔟 t) u := by
  induction t with
  | add t t' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul p x =>
    induction u with
    | add u u' h h' => simp only [map_add, h, h']
    | tmul q y => simp [mul_comm, Algebra.smul_def]

/-- The state in `F ⊗ W` of a polynomial vector field `D`, a one-form `ω` and a function `t` with
values in `𝔟`: the lift of `D` corrected by `ω`, plus the state of `t`. -/
def wakimotoState [Fintype ι] (B : FormalVertexAxioms R W) (j : 𝔟 →ₗ[R] W) :
    (𝒟 × Ω[O⁄R]) × O ⊗[R] 𝔟 →ₗ[R] F ⊗[R] W :=
  (((TensorProduct.mk R F W).flip B.vacuum) ∘ₗ derivationState.coprod oneFormState).coprod
    (couplingState j)

/-- The Wakimoto state in terms of its three components. -/
theorem wakimotoState_apply [Fintype ι] (B : FormalVertexAxioms R W) (j : 𝔟 →ₗ[R] W) (D : 𝒟)
    (ω : Ω[O⁄R]) (t : O ⊗[R] 𝔟) :
    wakimotoState B j ((D, ω), t) =
      (derivationState D + oneFormState ω) ⊗ₜ[R] B.vacuum + couplingState j t := (rfl)

end Coupling

section BetaGamma

variable [HasUniqueDiv (MvPolynomial (ι × (ℕ ⊕ ℕ)) R)] [Fintype ι]

/-- **The one-forms which correct the lift of an action.** Let `ρ` be an action of a Lie algebra `L`
by polynomial vector fields. The lifts of the fields `ρ x`, corrected by one-forms `φ x`, are affine
currents for the form `Φ` at the central value `a` exactly when `φ` trivializes the one-form of the
double contraction and the double pole is the constant `-a Φ(x, y)`. For `φ = 0` this says when the
uncorrected lift already gives affine currents. -/
theorem isAffineCurrentMap_derivationState_add_oneFormState_iff
    {Φ : LinearMap.BilinForm R L} {a : R} (ρ : L →ₗ⁅R⁆ 𝒟) (φ : L →ₗ[R] Ω[O⁄R]) :
    IsAffineCurrentMap Φ a (formalVertexAxioms (ι := ι))
        (derivationState ∘ₗ (ρ : L →ₗ[R] 𝒟) + oneFormState ∘ₗ φ) ↔
      (∀ x y, φ ⁅x, y⁆ = 𝓛[ρ x] (φ y) - 𝓛[ρ y] (φ x) +
        d ((ρ y).liftKaehlerDifferential (φ x)) - (ρ x).doubleContractionForm (ρ y)) ∧
      ∀ x y, (ρ x).liftKaehlerDifferential (φ y) + (ρ y).liftKaehlerDifferential (φ x) -
        (ρ x).doubleContraction (ρ y) = C (-(a * Φ x y)) := by
  have h0 (x y : L) := (ρ x).ncoeff_zero_field_derivationState_add_oneFormState (ρ y) (φ x) (φ y)
  have h1 (x y : L) := (ρ x).ncoeff_one_field_derivationState_add_oneFormState (ρ y) (φ x) (φ y)
  have hγ : Function.Injective γ := rename_injective _ fun i j h ↦ (Prod.ext_iff.mp h).1
  refine ⟨fun h ↦ ⟨fun x y ↦ oneFormState_injective ?_, fun x y ↦ hγ ?_⟩, fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · have := h.ncoeff_zero_field_apply x y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LieHom.coe_toLinearMap, h0,
      LieHom.map_lie, add_right_inj] at this
    exact this.symm
  · rw [← h1, rename_C, C_eq_smul_vacuum]
    exact h.ncoeff_one_field_apply x y
  · intro x y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LieHom.coe_toLinearMap, h0,
      LieHom.map_lie, h.1]
  · intro x y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LieHom.coe_toLinearMap, h1, h.2, rename_C,
      C_eq_smul_vacuum]
  · exact fun x y n hn ↦
      (ρ x).ncoeff_field_derivationState_add_oneFormState_of_two_le (ρ y) (φ x) (φ y) hn

end BetaGamma

section Products

variable [LieRing 𝔟] [LieAlgebra R 𝔟] [HasUniqueDiv (MvPolynomial (ι × (ℕ ⊕ ℕ)) R)]
  [HasUniqueDiv (MvPolynomial (ι × (ℕ ⊕ ℕ)) R ⊗[R] W)]
  {Ψ : LinearMap.BilinForm R 𝔟} {b : R} {B : FormalVertexAxioms R W} {j : 𝔟 →ₗ[R] W}

local notation "𝒜" => FormalVertexAxioms.tensorProduct (formalVertexAxioms (ι := ι) (R := R)) B

/-- The nonnegative products of two pure tensors, as sums over the products of the currents, of
which only those of order at most one are nonzero. -/
private theorem ncoeff_couplingState_tmul_tmul (hj : IsAffineCurrentMap Ψ b B j) (p q : O)
    (x y : 𝔟) {n : ℤ} (_ : 0 ≤ n) {P : ℕ} (hP : 2 ≤ n + P) :
    (((𝒜).field (couplingState j (p ⊗ₜ x)))[[n]]) (couplingState j (q ⊗ₜ y)) =
      ∑ i ∈ Finset.range P,
        (((formalVertexAxioms (R := R)).field (γ p))[[-(i : ℤ) - 1]]) (γ q) ⊗ₜ[R]
          ((B.field (j x))[[n + i]]) (j y) := by
  rw [couplingState_tmul, couplingState_tmul, FormalVertexAxioms.tensorProduct_field_tmul,
    ncoeff_normalOrder_rTensor_lTensor_tmul _ _ _ _ _ (P := P) (Q := 0)
    (fun i hi ↦ hj.ncoeff_field_apply_eq_zero_of_two_le x y (by omega))
    (fun i _ ↦ ncoeff_field_rename_inr_zero_of_nonneg p
      (pderiv_inl_rename_inr_zero · q) (by omega))]
  simp only [Finset.sum_range_zero, add_zero]

/-- The products of two functions with values in currents. -/
private theorem ncoeff_couplingState_couplingState (hj : IsAffineCurrentMap Ψ b B j)
    (t u : O ⊗[R] 𝔟) :
    (((𝒜).field (couplingState j t))[[0]]) (couplingState j u) =
        couplingState j ⁅t, u⁆ - oneFormState (b • couplingForm Ψ t u) ⊗ₜ[R] B.vacuum ∧
      (((𝒜).field (couplingState j t))[[1]]) (couplingState j u) =
        -(γ (b • Ψ.baseChange O t u) ⊗ₜ[R] B.vacuum) ∧
      ∀ n : ℤ, 2 ≤ n → (((𝒜).field (couplingState j t))[[n]]) (couplingState j u) = 0 := by
  -- The additivity of the bracket is stated below as `h` in each variable: over a polynomial ring,
  -- `simp` and `rw` do not identify the addition of the tensor product with that of the Lie ring,
  -- which they have yet to infer, so they cannot use `add_lie` and `lie_add` directly.
  induction t with
  | add t t' ht ht' =>
    refine ⟨?_, ?_, fun n hn ↦ ?_⟩
    · have h : ⁅t + t', u⁆ = ⁅t, u⁆ + ⁅t', u⁆ := add_lie t t' u
      simp only [h, map_add, LinearMap.add_apply, smul_add, TensorProduct.add_tmul, Pi.add_apply,
        ht.1, ht'.1]
      abel
    · simp only [map_add, LinearMap.add_apply, smul_add, TensorProduct.add_tmul, Pi.add_apply,
        ht.2.1, ht'.2.1, neg_add]
    · simp only [map_add, LinearMap.add_apply, Pi.add_apply, ht.2.2 n hn, ht'.2.2 n hn, add_zero]
  | tmul p x =>
    induction u with
    | add u u' hu hu' =>
      refine ⟨?_, ?_, fun n hn ↦ ?_⟩
      · have h : ⁅p ⊗ₜ[R] x, u + u'⁆ = ⁅p ⊗ₜ[R] x, u⁆ + ⁅p ⊗ₜ[R] x, u'⁆ :=
          lie_add (p ⊗ₜ[R] x : O ⊗[R] 𝔟) u u'
        simp only [h, map_add, smul_add, TensorProduct.add_tmul, hu.1, hu'.1]
        abel
      · simp only [map_add, smul_add, TensorProduct.add_tmul, hu.2.1, hu'.2.1, neg_add]
      · simp only [map_add, hu.2.2 n hn, hu'.2.2 n hn, add_zero]
    | tmul q y =>
      have h1 := ncoeff_neg_one_field_rename_inr_zero p (pderiv_inl_rename_inr_zero · q)
      refine ⟨?_, ?_, fun n hn ↦ ?_⟩
      · rw [ncoeff_couplingState_tmul_tmul hj p q x y le_rfl (P := 2) le_rfl]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
          neg_zero, zero_add, h1, hj.ncoeff_zero_field_apply, hj.ncoeff_one_field_apply,
          show (-1 + -1 : ℤ) = -2 from rfl, ncoeff_neg_two_field_rename_inr_zero, neg_smul,
          LieAlgebra.ExtendScalars.bracket_tmul, couplingState_tmul, couplingForm_tmul, map_mul,
          TensorProduct.tmul_neg, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul,
          mul_smul, sub_eq_add_neg]
      · rw [ncoeff_couplingState_tmul_tmul hj p q x y zero_le_one (P := 1) le_rfl]
        simp only [Finset.sum_range_one, Nat.cast_zero, neg_zero, zero_sub, add_zero, h1,
          hj.ncoeff_one_field_apply, neg_smul, LinearMap.BilinForm.baseChange_tmul, map_smul,
          map_mul, mul_smul, TensorProduct.tmul_neg, TensorProduct.tmul_smul,
          ← TensorProduct.smul_tmul']
      · rw [ncoeff_couplingState_tmul_tmul hj p q x y (by omega) (P := 0) (by simpa using hn),
          Finset.sum_range_zero]

variable [Fintype ι]

/-- A corrected vector field acts on functions with values in currents by its derivation. -/
private theorem ncoeff_tmul_vacuum_couplingState (D : 𝒟) (ω : Ω[O⁄R]) (t : O ⊗[R] 𝔟) :
    (((𝒜).field ((derivationState D + oneFormState ω) ⊗ₜ[R] B.vacuum))[[0]]) (couplingState j t) =
        couplingState j (D.toLinearMap.rTensor 𝔟 t) ∧
      ∀ n : ℤ, 0 < n → (((𝒜).field ((derivationState D + oneFormState ω) ⊗ₜ[R] B.vacuum))[[n]])
        (couplingState j t) = 0 := by
  have h0 := D.ncoeff_zero_field_derivationState_add_oneFormState_rename ω
  have h1 (n : ℤ) (hn : 0 < n) (p : O) :=
    D.ncoeff_field_derivationState_add_oneFormState_rename_of_pos ω p hn
  rw [FormalVertexAxioms.tensorProduct_field_left]
  generalize derivationState D + oneFormState ω = s at *
  induction t with
  | add t u ht hu =>
    exact ⟨by simp only [map_add, ht.1, hu.1], fun n hn ↦ by
      simp only [map_add, ht.2 n hn, hu.2 n hn, add_zero]⟩
  | tmul p x => exact ⟨by simp [h0], fun n hn ↦ by simp [h1 n hn]⟩

/-- The products of `ncoeff_tmul_vacuum_couplingState` in the other order, by skew symmetry. -/
private theorem ncoeff_couplingState_tmul_vacuum (D : 𝒟) (ω : Ω[O⁄R]) (t : O ⊗[R] 𝔟) :
    (((𝒜).field (couplingState j t))[[0]]) ((derivationState D + oneFormState ω) ⊗ₜ[R] B.vacuum) =
        -couplingState j (D.toLinearMap.rTensor 𝔟 t) ∧
      ∀ n : ℤ, 0 < n → (((𝒜).field (couplingState j t))[[n]])
        ((derivationState D + oneFormState ω) ⊗ₜ[R] B.vacuum) = 0 := by
  obtain ⟨h0, h1⟩ := ncoeff_tmul_vacuum_couplingState (B := B) (j := j) D ω t
  refine ⟨?_, fun n hn ↦ ?_⟩
  · rw [(𝒜).ncoeff_field_apply_eq_sum_ncoeff_field_apply_vacuum _ _ 0 1
      (fun k hk ↦ h1 k (by omega))]
    simp only [Finset.sum_range_one, Nat.cast_zero, add_zero, h0, neg_zero, zero_sub,
      (𝒜).ncoeff_neg_one_field_apply_vacuum]
    simp
  · rw [(𝒜).ncoeff_field_apply_eq_sum_ncoeff_field_apply_vacuum _ _ n 0
      (fun k hk ↦ h1 k (by omega)), Finset.sum_range_zero]

/-- The products of two Wakimoto states, expanded into the four products of their components. -/
private theorem ncoeff_wakimotoState (n : ℤ) (D E : 𝒟) (ω η : Ω[O⁄R]) (t u : O ⊗[R] 𝔟) :
    (((𝒜).field (wakimotoState B j ((D, ω), t)))[[n]]) (wakimotoState B j ((E, η), u)) =
      ((((formalVertexAxioms (R := R)).field (derivationState D + oneFormState ω))[[n]])
          (derivationState E + oneFormState η)) ⊗ₜ[R] B.vacuum +
        (((𝒜).field ((derivationState D + oneFormState ω) ⊗ₜ[R] B.vacuum))[[n]])
          (couplingState j u) +
        (((𝒜).field (couplingState j t))[[n]])
          ((derivationState E + oneFormState η) ⊗ₜ[R] B.vacuum) +
        (((𝒜).field (couplingState j t))[[n]]) (couplingState j u) := by
  have hleft (s v : F) : (((𝒜).field (s ⊗ₜ[R] B.vacuum))[[n]]) (v ⊗ₜ[R] B.vacuum) =
      ((((formalVertexAxioms (R := R)).field s)[[n]]) v) ⊗ₜ[R] B.vacuum := by
    rw [FormalVertexAxioms.tensorProduct_field_left, ncoeff_rTensor, LinearMap.rTensor_tmul]
  rw [← hleft, wakimotoState_apply, wakimotoState_apply]
  generalize derivationState D + oneFormState ω = s
  generalize derivationState E + oneFormState η = v
  simp only [map_add, Pi.add_apply, LinearMap.add_apply]
  abel

/-- **The simple pole of two Wakimoto states** is a Wakimoto state. -/
theorem ncoeff_zero_field_wakimotoState (hj : IsAffineCurrentMap Ψ b B j)
    (D E : 𝒟) (ω η : Ω[O⁄R]) (t u : O ⊗[R] 𝔟) :
    (((𝒜).field (wakimotoState B j ((D, ω), t)))[[0]]) (wakimotoState B j ((E, η), u)) =
      wakimotoState B j ((⁅D, E⁆, 𝓛[D] η - 𝓛[E] ω + d (E.liftKaehlerDifferential ω) -
          D.doubleContractionForm E - b • couplingForm Ψ t u),
        D.toLinearMap.rTensor 𝔟 u - E.toLinearMap.rTensor 𝔟 t + ⁅t, u⁆) := by
  rw [ncoeff_wakimotoState, D.ncoeff_zero_field_derivationState_add_oneFormState,
    (ncoeff_tmul_vacuum_couplingState D ω u).1, (ncoeff_couplingState_tmul_vacuum E η t).1,
    (ncoeff_couplingState_couplingState hj t u).1, wakimotoState_apply]
  simp only [map_add, map_sub, TensorProduct.add_tmul, TensorProduct.sub_tmul]
  abel

/-- **The double pole of two Wakimoto states** is a function of the gamma variables. -/
theorem ncoeff_one_field_wakimotoState (hj : IsAffineCurrentMap Ψ b B j)
    (D E : 𝒟) (ω η : Ω[O⁄R]) (t u : O ⊗[R] 𝔟) :
    (((𝒜).field (wakimotoState B j ((D, ω), t)))[[1]]) (wakimotoState B j ((E, η), u)) =
      γ (D.liftKaehlerDifferential η + E.liftKaehlerDifferential ω - D.doubleContraction E -
        b • Ψ.baseChange O t u) ⊗ₜ[R] B.vacuum := by
  rw [ncoeff_wakimotoState, D.ncoeff_one_field_derivationState_add_oneFormState,
    (ncoeff_tmul_vacuum_couplingState D ω u).2 1 one_pos,
    (ncoeff_couplingState_tmul_vacuum E η t).2 1 one_pos,
    (ncoeff_couplingState_couplingState hj t u).2.1]
  simp only [map_sub, map_add, TensorProduct.sub_tmul, TensorProduct.add_tmul]
  abel

/-- If the double pole of two Wakimoto states is a constant function, it is a multiple of the
vacuum. -/
theorem ncoeff_one_field_wakimotoState_eq_smul_vacuum (hj : IsAffineCurrentMap Ψ b B j)
    {D E : 𝒟} {ω η : Ω[O⁄R]} {t u : O ⊗[R] 𝔟} {r : R}
    (h : D.liftKaehlerDifferential η + E.liftKaehlerDifferential ω - D.doubleContraction E -
      b • Ψ.baseChange O t u = C r) :
    (((𝒜).field (wakimotoState B j ((D, ω), t)))[[1]]) (wakimotoState B j ((E, η), u)) =
      r • (𝒜).vacuum := by
  rw [ncoeff_one_field_wakimotoState hj, h, rename_C, C_eq_smul_vacuum,
    FormalVertexAxioms.tensorProduct_vacuum, TensorProduct.smul_tmul']

/-- The order of the pole between two Wakimoto states is at most two. -/
theorem ncoeff_field_wakimotoState_of_two_le (hj : IsAffineCurrentMap Ψ b B j)
    (D E : 𝒟) (ω η : Ω[O⁄R]) (t u : O ⊗[R] 𝔟) {n : ℤ} (hn : 2 ≤ n) :
    (((𝒜).field (wakimotoState B j ((D, ω), t)))[[n]]) (wakimotoState B j ((E, η), u)) = 0 := by
  rw [ncoeff_wakimotoState, D.ncoeff_field_derivationState_add_oneFormState_of_two_le E ω η hn,
    (ncoeff_tmul_vacuum_couplingState D ω u).2 n (by omega),
    (ncoeff_couplingState_tmul_vacuum E η t).2 n (by omega),
    (ncoeff_couplingState_couplingState hj t u).2.2 n hn]
  simp only [TensorProduct.zero_tmul, add_zero]

/-- **The criterion for a free-field realization of Wakimoto type.** Let `ρ` be an action of `L` by
polynomial vector fields, `c` a correction with values in the currents `j` of `B`, and `φ` a
correction by one-forms. If `c` satisfies `hc`, which makes `ρ + c` a homomorphism to the
semidirect product, `φ` satisfies `hφ`, which cancels the anomaly of the simple poles, and the
double poles are the constants `-a Φ(x, y)`, then the states `ρ x + φ x + c x` are affine currents
of `L` for `Φ` at the central value `a`. -/
theorem isAffineCurrentMap_wakimotoState (hj : IsAffineCurrentMap Ψ b B j)
    {Φ : LinearMap.BilinForm R L} {a : R} {ρ : L →ₗ⁅R⁆ 𝒟} {φ : L →ₗ[R] Ω[O⁄R]}
    {c : L →ₗ[R] O ⊗[R] 𝔟}
    (hc : ∀ x y, c ⁅x, y⁆ =
      (ρ x).toLinearMap.rTensor 𝔟 (c y) - (ρ y).toLinearMap.rTensor 𝔟 (c x) + ⁅c x, c y⁆)
    (hφ : ∀ x y, φ ⁅x, y⁆ = 𝓛[ρ x] (φ y) - 𝓛[ρ y] (φ x) +
      d ((ρ y).liftKaehlerDifferential (φ x)) - (ρ x).doubleContractionForm (ρ y) -
        b • couplingForm Ψ (c x) (c y))
    (hΦ : ∀ x y, (ρ x).liftKaehlerDifferential (φ y) + (ρ y).liftKaehlerDifferential (φ x) -
      (ρ x).doubleContraction (ρ y) - b • Ψ.baseChange O (c x) (c y) = C (-(a * Φ x y))) :
    IsAffineCurrentMap Φ a (𝒜) (wakimotoState B j ∘ₗ ((ρ : L →ₗ[R] 𝒟).prod φ).prod c) where
  ncoeff_zero_field_apply x y := by
    simp only [LinearMap.comp_apply, LinearMap.prod_apply, Function.prod_apply,
      LieHom.coe_toLinearMap]
    rw [ncoeff_zero_field_wakimotoState hj, ← hφ x y, ← hc x y, LieHom.map_lie]
  ncoeff_one_field_apply x y := by
    simp only [LinearMap.comp_apply, LinearMap.prod_apply, Function.prod_apply,
      LieHom.coe_toLinearMap]
    exact ncoeff_one_field_wakimotoState_eq_smul_vacuum hj (hΦ x y)
  ncoeff_field_apply_eq_zero_of_two_le x y n hn := by
    simp only [LinearMap.comp_apply, LinearMap.prod_apply, Function.prod_apply]
    exact ncoeff_field_wakimotoState_of_two_le hj _ _ _ _ _ _ hn

end Products

end TauCeti.CurrentAlgebra
