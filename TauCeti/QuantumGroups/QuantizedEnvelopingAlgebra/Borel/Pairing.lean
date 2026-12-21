/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AddChar.MonoidAlgebra
public import TauCeti.Algebra.HopfAlgebra.SkewHopfPairing
public import TauCeti.QuantumGroups.HalfAlgebra.Hopf.InverseBraiding
public import TauCeti.QuantumGroups.HalfAlgebra.Hopf.Pairing
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Borel.NegativeCoproduct
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Borel.Triangular

import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import TauCeti.Algebra.MonoidAlgebra.TensorProduct

/-!
# The pairing of the Borel subalgebras

Let `U = U_q(D)` with `q ≠ 0`, let `B` be Lusztig's form on the half `f` at `q` with arbitrary
norms `γᵢ = B(θᵢ, θᵢ)` (`TauCeti.halfPairingWithNorms`), and let `β : Y × Y → K` be a bicharacter
with `β(dᵢhᵢ, y) = q^(-⟨αᵢ, y⟩) = β(y, dᵢhᵢ)`. The **Borel pairing** is the bilinear form
`B₊ × B₋ → K` given in the coordinates `B₊ ≅ f ⊗ K[Y] ≅ B₋` of
`TauCeti.QuantizedEnvelopingAlgebra.positiveBorelEquiv` and `negativeBorelEquiv` by

  `φ(E(x) K_y, F(z) K_w) = B(x, z) β(y, w)`.

This is the skew form of Jantzen's pairing `(F K_μ, E K_ν) = (F, E) q^(-(μ, ν))`.

The skew-Hopf axioms hold for every choice of norms, since they are homogeneous in each simple
root; the norms only rescale `Eᵢ` against `Fᵢ`. The cross rule of the Drinfeld double recovers the
relation `EᵢFᵢ - FᵢEᵢ = γᵢ (Kᵢ⁻¹ - Kᵢ)` with this coproduct (`Δ Eᵢ = Eᵢ ⊗ 1 + Kᵢ ⊗ Eᵢ`,
`Δ Fᵢ = Fᵢ ⊗ Kᵢ⁻¹ + 1 ⊗ Fᵢ`). The double itself has two copies of the torus; for
`γᵢ = (qᵢ⁻¹ - qᵢ)⁻¹` it is its quotient identifying the two copies that realises `U`.

The bicharacter `β` is part of the data. Pairing grouplike elements always gives a bicharacter, and
its values at `dᵢhᵢ` are forced when `γᵢ ≠ 0`: pairing `K_y Eᵢ K_(-y) = q^⟨αᵢ, y⟩ Eᵢ` with `Fᵢ`
forces `β(y, dᵢhᵢ)`, and pairing `Eᵢ` with `K_y Fᵢ K_(-y) = q^(-⟨αᵢ, y⟩) Fᵢ` forces `β(dᵢhᵢ, y)`.
When `γᵢ = 0` these relations give no condition. Such a `β` need not exist over `K`: for `sl₂` with
`Y = ℤϖ` and `h = 2ϖ`, the value `β(ϖ, ϖ)` is a square root of `q⁻¹`. A toral form and a unit `t`
with `t^N = q⁻¹` give one.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.borelPairing`: the Borel pairing `B₊ × B₋ → K`.
* `TauCeti.QuantizedEnvelopingAlgebra.borelSkewHopfPairing`: the Borel pairing as a
  skew-Hopf pairing.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.borelPairing_positiveBorelEquiv_negativeBorelEquiv`: the
  pairing in coordinates.
* `TauCeti.QuantizedEnvelopingAlgebra.borelPairing_one_left`, `borelPairing_one_right`: pairing
  with `1` is the counit.
* `TauCeti.QuantizedEnvelopingAlgebra.borelPairing_mul_left`, `borelPairing_mul_right`: the
  pairing turns multiplication in one factor into comultiplication in the other.
* `TauCeti.QuantizedEnvelopingAlgebra.borelPairing_e_f`, `borelPairing_k_k`, `borelPairing_e_k`,
  `borelPairing_k_f`: the values on generators.

## References

* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  §6.12 and Lemma 6.16.
* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), §4.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]

/-! ### The Borel pairing -/

variable (D : CartanDatum ι X Y) {q : K} (hq : q ≠ 0) (γ : ι → K) (β : AddChar Y (AddChar Y K))

local notation "H" => Half (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "Bf" => halfPairingWithNorms (cartanBraiding D q) (cartanBraiding_symm D q) γ

/-- The Borel pairing in coordinates: `(x ⊗ e_y, z ⊗ e_w) ↦ B(x, z) β(y, w)` on `f ⊗ K[Y]`. -/
def borelPairingCoord : LinearMap.BilinForm K (H ⊗[K] AddMonoidAlgebra K Y) :=
  LinearMap.BilinForm.tmul Bf (AddChar.addMonoidAlgebraBilinForm β)

@[simp]
theorem borelPairingCoord_tmul (x z : H) (a b : AddMonoidAlgebra K Y) :
    borelPairingCoord D γ β (x ⊗ₜ a) (z ⊗ₜ b) =
      Bf x z * AddChar.addMonoidAlgebraBilinForm β a b := by
  simp [borelPairingCoord, mul_comm]

/-- **The Borel pairing** `B₊ × B₋ → K`, `φ(E(x) K_y, F(z) K_w) = B(x, z) β(y, w)`. -/
def borelPairing : positiveBorel D q →ₗ[K] negativeBorel D q →ₗ[K] K :=
  (borelPairingCoord D γ β).compl₁₂ (positiveBorelEquiv hq).symm.toLinearMap
    (negativeBorelEquiv hq).symm.toLinearMap

/-- The Borel pairing is the pairing of the coordinates. -/
theorem borelPairing_apply (a : positiveBorel D q) (b : negativeBorel D q) :
    borelPairing D hq γ β a b =
      borelPairingCoord D γ β ((positiveBorelEquiv hq).symm a)
        ((negativeBorelEquiv hq).symm b) := by
  simp [borelPairing]

/-- The Borel pairing in the coordinates `B₊ ≅ f ⊗ K[Y] ≅ B₋`. -/
@[simp]
theorem borelPairing_positiveBorelEquiv_negativeBorelEquiv (v w : H ⊗[K] AddMonoidAlgebra K Y) :
    borelPairing D hq γ β (positiveBorelEquiv hq v) (negativeBorelEquiv hq w) =
      borelPairingCoord D γ β v w := by
  simp [borelPairing_apply]

variable {D}

/-- **Pairing with the unit of `B₊` is the counit of `B₋`.** -/
theorem borelPairing_one_left (b : negativeBorel D q) :
    borelPairing D hq γ β 1 b = Coalgebra.counit (R := K) b := by
  obtain ⟨w, rfl⟩ := (negativeBorelEquiv hq).surjective b
  rw [(isHopfSubalgebra_negativeBorel D q).counit_apply, coe_negativeBorelEquiv_apply,
    ← (positiveBorelEquiv hq).apply_symm_apply 1, positiveBorelEquiv_symm_one,
    borelPairing_positiveBorelEquiv_negativeBorelEquiv]
  induction w using TensorProduct.inductionOn with
  | tmul z a =>
    simp [AddChar.addMonoidAlgebraBilinForm_one_left]
  | add v w hv hw => simp only [map_add, hv, hw]

/-- **Pairing with the unit of `B₋` is the counit of `B₊`.** -/
theorem borelPairing_one_right (a : positiveBorel D q) :
    borelPairing D hq γ β a 1 = Coalgebra.counit (R := K) a := by
  obtain ⟨v, rfl⟩ := (positiveBorelEquiv hq).surjective a
  rw [(isHopfSubalgebra_positiveBorel D q).counit_apply, coe_positiveBorelEquiv_apply,
    ← (negativeBorelEquiv hq).apply_symm_apply 1, negativeBorelEquiv_symm_one,
    borelPairing_positiveBorelEquiv_negativeBorelEquiv]
  induction v using TensorProduct.inductionOn with
  | tmul z a =>
    simp [AddChar.addMonoidAlgebraBilinForm_one_right]
  | add v w hv hw => simp only [map_add, LinearMap.add_apply, hv, hw]

/-! ### Values on generators -/

/-- `φ(Eᵢ, Fⱼ) = δᵢⱼ γᵢ`. -/
@[simp]
theorem borelPairing_e_f (i j : ι) :
    borelPairing D hq γ β ⟨e D q i, e_mem_positiveBorel D q i⟩
        ⟨f D q j, f_mem_negativeBorel D q j⟩ =
      if i = j then γ i else 0 := by
  simp [borelPairing_apply, AddChar.addMonoidAlgebraBilinForm_one_left]

/-- `φ(K_y, K_w) = β(y, w)`. -/
@[simp]
theorem borelPairing_k_k (y w : Y) :
    borelPairing D hq γ β ⟨k D q y, k_mem_positiveBorel D q y⟩
        ⟨k D q w, k_mem_negativeBorel D q w⟩ = β y w := by
  simp [borelPairing_apply]

/-- `φ(Eᵢ, K_w) = 0`. -/
@[simp]
theorem borelPairing_e_k (i : ι) (w : Y) :
    borelPairing D hq γ β ⟨e D q i, e_mem_positiveBorel D q i⟩
        ⟨k D q w, k_mem_negativeBorel D q w⟩ = 0 := by
  simp [borelPairing_apply]

/-- `φ(K_y, Fⱼ) = 0`. -/
@[simp]
theorem borelPairing_k_f (y : Y) (j : ι) :
    borelPairing D hq γ β ⟨k D q y, k_mem_positiveBorel D q y⟩
        ⟨f D q j, f_mem_negativeBorel D q j⟩ = 0 := by
  simp [borelPairing_apply]

/-! ### Extending the pairing to `U` in one argument -/

/-- `x ⊗ a ⊗ z ↦ ε(z) x ⊗ a`, discarding the third factor by the augmentation. -/
private def augThird : H ⊗[K] (AddMonoidAlgebra K Y ⊗[K] H) →ₗ[K] H ⊗[K] AddMonoidAlgebra K Y :=
  (TensorProduct.rid K _).toLinearMap ∘ₗ
    LinearMap.lTensor _
        (halfAugmentation (cartanBraiding D q) (cartanBraiding_symm D q)).toLinearMap ∘ₗ
      (TensorProduct.assoc K H (AddMonoidAlgebra K Y) H).symm.toLinearMap

private theorem augThird_tmul (x z : H) (a : AddMonoidAlgebra K Y) :
    augThird (D := D) (x ⊗ₜ (a ⊗ₜ z)) =
      halfAugmentation (cartanBraiding D q) (cartanBraiding_symm D q) z • (x ⊗ₜ a) := by
  simp [augThird, TensorProduct.smul_tmul']

private theorem oppositeTriangularEquiv_symm_positiveBorelMap (v : H ⊗[K] AddMonoidAlgebra K Y) :
    augThird (D := D) ((oppositeTriangularEquiv hq).symm (positiveBorelMap D q v)) = v := by
  induction v using TensorProduct.inductionOn with
  | tmul x a =>
    have : positiveBorelMap D q (x ⊗ₜ a) = oppositeTriangularEquiv hq (x ⊗ₜ (a ⊗ₜ 1)) := by
      simp
    rw [this, LinearEquiv.symm_apply_apply, augThird_tmul, map_one, one_smul]
  | add v w hv hw => rw [map_add, map_add, map_add, hv, hw]

private theorem triangularEquiv_symm_negativeBorelMap (v : H ⊗[K] AddMonoidAlgebra K Y) :
    augThird (D := D) ((triangularEquiv hq).symm (negativeBorelMap D q v)) = v := by
  induction v using TensorProduct.inductionOn with
  | tmul x a =>
    have : negativeBorelMap D q (x ⊗ₜ a) = triangularEquiv hq (x ⊗ₜ (a ⊗ₜ 1)) := by
      simp
    rw [this, LinearEquiv.symm_apply_apply, augThird_tmul, map_one, one_smul]
  | add v w hv hw => rw [map_add, map_add, map_add, hv, hw]

/-- The functional `φ(·, b)` extended to `U` through the opposite triangular decomposition,
`x(E) a(K) z(F) ↦ ε(z) φ(E(x) a(K), b)`. -/
private def extLeft (b : negativeBorel D q) : U →ₗ[K] K :=
  LinearMap.flip (borelPairingCoord D γ β) ((negativeBorelEquiv hq).symm b) ∘ₗ augThird (D := D) ∘ₗ
    (oppositeTriangularEquiv hq).symm.toLinearMap

/-- The functional `φ(a, ·)` extended to `U` through the triangular decomposition,
`x(F) a(K) z(E) ↦ ε(z) φ(a, F(x) a(K))`. -/
private def extRight (a : positiveBorel D q) : U →ₗ[K] K :=
  borelPairingCoord D γ β ((positiveBorelEquiv hq).symm a) ∘ₗ augThird (D := D) ∘ₗ
    (triangularEquiv hq).symm.toLinearMap

private theorem extLeft_coe (a : positiveBorel D q) (b : negativeBorel D q) :
    extLeft (hq := hq) (γ := γ) (β := β) b (a : U) = borelPairing D hq γ β a b := by
  rw [borelPairing_apply, ← positiveBorelMap_positiveBorelEquiv_symm hq a]
  simp only [extLeft, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    oppositeTriangularEquiv_symm_positiveBorelMap, LinearMap.flip_apply]

private theorem extRight_coe (a : positiveBorel D q) (b : negativeBorel D q) :
    extRight (hq := hq) (γ := γ) (β := β) a (b : U) = borelPairing D hq γ β a b := by
  rw [borelPairing_apply, ← negativeBorelMap_negativeBorelEquiv_symm hq b]
  simp only [extRight, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    triangularEquiv_symm_negativeBorelMap]

/-- The coproduct of `B₊` paired against `b ⊗ b'` is computed by the coproduct of `U`. -/
private theorem map_flip_comul (a : positiveBorel D q) (b b' : negativeBorel D q) :
    TensorProduct.map ((borelPairing D hq γ β).flip b) ((borelPairing D hq γ β).flip b')
        (Coalgebra.comul (R := K) a) =
      TensorProduct.map (extLeft (hq := hq) (γ := γ) (β := β) b)
        (extLeft (hq := hq) (γ := γ) (β := β) b')
        (comulAlgHom D q a) := by
  have h (b : negativeBorel D q) : (borelPairing D hq γ β).flip b =
      extLeft (hq := hq) (γ := γ) (β := β) b ∘ₗ (positiveBorel D q).val.toLinearMap :=
    LinearMap.ext fun a => by simp [extLeft_coe]
  rw [h, h, (isHopfSubalgebra_positiveBorel D q).comul_apply,
    (isHopfSubalgebra_positiveBorel D q).map_comp_val_comulAlgHom, bialgebra_comul,
    AlgHom.toLinearMap_apply]

/-- The coproduct of `B₋` paired against `a' ⊗ a` is computed by the coproduct of `U`. -/
private theorem map_comul (a a' : positiveBorel D q) (b : negativeBorel D q) :
    TensorProduct.map (borelPairing D hq γ β a') (borelPairing D hq γ β a)
        (Coalgebra.comul (R := K) b) =
      TensorProduct.map (extRight (hq := hq) (γ := γ) (β := β) a')
        (extRight (hq := hq) (γ := γ) (β := β) a)
        (comulAlgHom D q b) := by
  have h (a : positiveBorel D q) : borelPairing D hq γ β a =
      extRight (hq := hq) (γ := γ) (β := β) a ∘ₗ (negativeBorel D q).val.toLinearMap :=
    LinearMap.ext fun b => by simp [extRight_coe]
  rw [h, h, (isHopfSubalgebra_negativeBorel D q).comul_apply,
    (isHopfSubalgebra_negativeBorel D q).map_comp_val_comulAlgHom, bialgebra_comul,
    AlgHom.toLinearMap_apply]

/-! ### Degrees -/

local notation "wt" ν => Finsupp.linearCombination ℤ D.root
  (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν)

omit [DecidableEq ι] in
include hq in
/-- `β(κ(ν), y) = q^(-⟨Σ νᵢ αᵢ, y⟩)`. -/
private theorem beta_degreeTorus_left
    (hβl : ∀ i y, β (D.simpleTorus i) y = q ^ (-D.pairing (D.root i) y)) (ν : ι →₀ ℕ) (y : Y) :
    β (D.degreeTorus ν) y = q ^ (-D.pairing (wt ν) y) := by
  induction ν using Finsupp.induction_linear with
  | zero => simp [D.degreeTorus_zero]
  | add μ ν hμ hν =>
    rw [D.degreeTorus_add, AddChar.map_add_eq_mul, mul_apply, hμ, hν, map_add, map_add, map_add,
      LinearMap.add_apply, neg_add, zpow_add₀ hq]
  | single i n =>
    rw [D.degreeTorus_single, AddChar.map_nsmul_eq_pow, pow_apply, hβl]
    simp [Finsupp.linearCombination_single, ← zpow_natCast, ← zpow_mul, mul_comm]

omit [DecidableEq ι] in
include hq in
/-- `β(y, κ(ν)) = q^(-⟨Σ νᵢ αᵢ, y⟩)`. -/
private theorem beta_degreeTorus_right
    (hβr : ∀ i y, β y (D.simpleTorus i) = q ^ (-D.pairing (D.root i) y)) (ν : ι →₀ ℕ) (y : Y) :
    β y (D.degreeTorus ν) = q ^ (-D.pairing (wt ν) y) := by
  induction ν using Finsupp.induction_linear with
  | zero => simp [D.degreeTorus_zero]
  | add μ ν hμ hν =>
    rw [D.degreeTorus_add, AddChar.map_add_eq_mul, hμ, hν, map_add, map_add, map_add,
      LinearMap.add_apply, neg_add, zpow_add₀ hq]
  | single i n =>
    rw [D.degreeTorus_single, AddChar.map_nsmul_eq_pow, hβr]
    simp [Finsupp.linearCombination_single, ← zpow_natCast, ← zpow_mul, mul_comm]

omit [DecidableEq ι] in
private theorem wt_neg (ν : ι →₀ ℕ) :
    Finsupp.linearCombination ℤ D.root (-Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν)
      = -(wt ν) := map_neg _ _

/-! ### The coproduct of `B₊` against products in `B₋` -/

local notation "ℋ" => halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "ψq" => AddChar.finsuppBichar (cartanBraiding D q)
local notation "hψq" => AddChar.finsuppBichar_single_single (cartanBraiding D q)

variable (hβl : ∀ i y, β (D.simpleTorus i) y = q ^ (-D.pairing (D.root i) y))
variable (hβr : ∀ i y, β y (D.simpleTorus i) = q ^ (-D.pairing (D.root i) y))

private theorem extLeft_positiveBorelMap (b : negativeBorel D q) (v : H ⊗[K] AddMonoidAlgebra K Y) :
    extLeft (hq := hq) (γ := γ) (β := β) b (positiveBorelMap D q v) =
      borelPairing D hq γ β (positiveBorelEquiv hq v) b := by
  rw [← coe_positiveBorelEquiv_apply hq v, extLeft_coe]

private theorem extRight_negativeBorelMap (a : positiveBorel D q)
    (v : H ⊗[K] AddMonoidAlgebra K Y) :
    extRight (hq := hq) (γ := γ) (β := β) a (negativeBorelMap D q v) =
      borelPairing D hq γ β a (negativeBorelEquiv hq v) := by
  rw [← coe_negativeBorelEquiv_apply hq v, extRight_coe]

/-- The coproduct side of `borelPairing_mul_right`, as a functional of the braided coproduct of
the `f`-coordinate of the element of `B₊`. -/
private theorem mul'_comp_map_extLeft_positiveBorelComul (y : Y) (z : H) {m : ι →₀ ℕ} {z' : H}
    (hz' : z' ∈ ℋ m) (w w' : Y) :
    LinearMap.mul' K K ∘ₗ TensorProduct.map (extLeft (hq := hq) (γ := γ) (β := β)
        (negativeBorelEquiv hq (z ⊗ₜ AddMonoidAlgebra.single w 1)))
        (extLeft (hq := hq) (γ := γ) (β := β)
          (negativeBorelEquiv hq (z' ⊗ₜ AddMonoidAlgebra.single w' 1)))
        ∘ₗ LinearMap.mulRight K (k D q y ⊗ₜ[K] k D q y) ∘ₗ
        (positiveBorelComul D q ψq hψq hq).toLinearMap =
      (β (D.degreeTorus m) w * β y w * β y w') • (LinearMap.BilinForm.tmul Bf Bf (z ⊗ₜ z') ∘ₗ
        (BraidedTensorProduct.ofLinearEquiv ℋ ℋ ψq).symm.toLinearMap) := by
  have hsymm := (isSymm_halfPairingWithNorms (cartanBraiding D q) (cartanBraiding_symm D q)
    γ).eq
  refine BraidedTensorProduct.linearMap_ext_of_mem ℋ ℋ ψq fun i j a₁ _ a₂ ha₂ => ?_
  have h₁ : positiveHalf D q a₁ * k D q (D.degreeTorus j) * k D q y =
      positiveBorelMap D q (a₁ ⊗ₜ AddMonoidAlgebra.single (D.degreeTorus j + y) 1) := by
    simp [mul_assoc]
  have h₂ : positiveHalf D q a₂ * k D q y =
      positiveBorelMap D q (a₂ ⊗ₜ AddMonoidAlgebra.single y 1) := by
    simp
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    positiveBorelComul_tmul_of_mem D q ψq hψq hq a₁ ha₂, LinearMap.mulRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, h₁, h₂, TensorProduct.map_tmul,
    LinearMap.mul'_apply, extLeft_positiveBorelMap,
    borelPairing_positiveBorelEquiv_negativeBorelEquiv, borelPairingCoord_tmul,
    AddChar.addMonoidAlgebraBilinForm_single, one_mul, LinearMap.smul_apply,
    LinearEquiv.coe_toLinearMap,
    BraidedTensorProduct.ofLinearEquiv_symm_apply, BraidedTensorProduct.toTensorProduct_tmul,
    LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul]
  by_cases hj : j = m
  · subst hj
    rw [AddChar.map_add_eq_mul, mul_apply, hsymm a₁ z, hsymm a₂ z']
    ring
  · rw [halfPairingWithNorms_eq_zero_of_mem_halfGradedPiece_of_ne _ _ _ hj ha₂ hz',
      halfPairingWithNorms_eq_zero_of_mem_halfGradedPiece_of_ne _ _ _ (Ne.symm hj) hz' ha₂]
    ring

include hβl in
private theorem mul_right_homogeneous (x : H) (y : Y) (z : H) {m : ι →₀ ℕ} {z' : H}
    (hz' : z' ∈ ℋ m) (w w' : Y) :
    borelPairing D hq γ β (positiveBorelEquiv hq (x ⊗ₜ AddMonoidAlgebra.single y 1))
        (negativeBorelEquiv hq (z ⊗ₜ AddMonoidAlgebra.single w 1) *
          negativeBorelEquiv hq (z' ⊗ₜ AddMonoidAlgebra.single w' 1)) =
      LinearMap.mul' K K (TensorProduct.map
        ((borelPairing D hq γ β).flip (negativeBorelEquiv hq (z ⊗ₜ AddMonoidAlgebra.single w 1)))
        ((borelPairing D hq γ β).flip (negativeBorelEquiv hq (z' ⊗ₜ AddMonoidAlgebra.single w' 1)))
        (Coalgebra.comul (R := K) (positiveBorelEquiv hq (x ⊗ₜ AddMonoidAlgebra.single y 1)))) := by
  have hsymm := (isSymm_halfPairingWithNorms (cartanBraiding D q) (cartanBraiding_symm D q)
    γ).eq
  have hcomul : comulAlgHom D q (positiveBorelMap D q (x ⊗ₜ AddMonoidAlgebra.single y 1)) =
      positiveBorelComul D q ψq hψq hq
        (halfComul (cartanBraiding D q) (cartanBraiding_symm D q) ψq hψq x) *
          (k D q y ⊗ₜ[K] k D q y) := by
    simp [comulAlgHom_positiveHalf D q ψq hψq hq]
  have h := LinearMap.congr_fun
    (mul'_comp_map_extLeft_positiveBorelComul hq γ β y z hz' w w')
    (halfComul (cartanBraiding D q) (cartanBraiding_symm D q) ψq hψq x)
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.mulRight_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
    BraidedTensorProduct.ofLinearEquiv_symm_apply] at h
  rw [map_flip_comul, coe_positiveBorelEquiv_apply, hcomul, h, ← halfPairingWithNorms_mul_left,
    hsymm, beta_degreeTorus_left (hq := hq) (β := β) (hβl := hβl), negativeBorelEquiv_mul hq z hz']
  simp only [map_smul, borelPairing_positiveBorelEquiv_negativeBorelEquiv, borelPairingCoord_tmul,
    AddChar.addMonoidAlgebraBilinForm_single, AddChar.map_add_eq_mul, smul_eq_mul]
  ring

include hβl in
/-- **A product in `B₋` pairs with the coproduct of `B₊`.** -/
theorem borelPairing_mul_right (a : positiveBorel D q) (b b' : negativeBorel D q) :
    borelPairing D hq γ β a (b * b') =
      LinearMap.mul' K K (TensorProduct.map ((borelPairing D hq γ β).flip b)
        ((borelPairing D hq γ β).flip b') (Coalgebra.comul (R := K) a)) := by
  obtain ⟨v, rfl⟩ := (positiveBorelEquiv hq).surjective a
  obtain ⟨u, rfl⟩ := (negativeBorelEquiv hq).surjective b
  obtain ⟨u', rfl⟩ := (negativeBorelEquiv hq).surjective b'
  induction v using AddMonoidAlgebra.tmul_single_induction ℋ with
  | zero => simp
  | add v₁ v₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | smul c v h => simp only [map_smul, LinearMap.smul_apply, h]
  | tmul_single _ x _ y =>
  induction u using AddMonoidAlgebra.tmul_single_induction ℋ with
  | zero => simp
  | add u₁ u₂ h₁ h₂ =>
    simp only [map_add, add_mul, LinearMap.add_apply, TensorProduct.map_add_left, h₁, h₂]
  | smul c u h =>
    simp only [map_smul, smul_mul_assoc, LinearMap.smul_apply, TensorProduct.map_smul_left, h]
  | tmul_single _ z _ w =>
  induction u' using AddMonoidAlgebra.tmul_single_induction ℋ with
  | zero => simp
  | add u₁ u₂ h₁ h₂ =>
    simp only [map_add, mul_add, LinearMap.add_apply, TensorProduct.map_add_right, h₁, h₂]
  | smul c u h =>
    simp only [map_smul, mul_smul_comm, LinearMap.smul_apply, TensorProduct.map_smul_right, h]
  | tmul_single _ z' hz' w' => exact mul_right_homogeneous hq γ β hβl x y z hz' w w'

/-! ### The coproduct of `B₋` against products in `B₊` -/

local notation "ψ'" => AddChar.finsuppBichar (cartanBraiding D q⁻¹)
local notation "hψ'" => AddChar.finsuppBichar_single_single (cartanBraiding D q⁻¹)
include hβr in
/-- The coproduct side of `borelPairing_mul_left`, as a functional of the braided coproduct of
the `f`-coordinate of the element of `B₋`. -/
private theorem mul'_comp_map_extRight_negativeBorelComul (x : H) (y : Y) {n : ι →₀ ℕ} {x' : H}
    (hx' : x' ∈ ℋ n) (y' w : Y) :
    LinearMap.mul' K K ∘ₗ TensorProduct.map (extRight (hq := hq) (γ := γ) (β := β)
        (positiveBorelEquiv hq (x' ⊗ₜ AddMonoidAlgebra.single y' 1)))
        (extRight (hq := hq) (γ := γ) (β := β)
          (positiveBorelEquiv hq (x ⊗ₜ AddMonoidAlgebra.single y 1)))
        ∘ₗ LinearMap.mulRight K (k D q w ⊗ₜ[K] k D q w) ∘ₗ
        (negativeBorelComul D hq ψ' hψ').toLinearMap ∘ₗ
        (halfBraidedFlip (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
          (cartanBraiding_inv_mul_cancel D hq) ψq ψ' hψq hψ').toLinearMap =
      (q ^ D.pairing (wt n) y * β y w * β y' w) • (LinearMap.BilinForm.tmul Bf Bf (x ⊗ₜ x') ∘ₗ
        (BraidedTensorProduct.ofLinearEquiv ℋ ℋ ψq).symm.toLinearMap) := by
  refine BraidedTensorProduct.linearMap_ext_of_mem ℋ ℋ ψq fun i j a₁ ha₁ a₂ ha₂ => ?_
  have hscalar := AddChar.apply_swap_mul_apply_eq_one_of_mul_eq_one (cartanBraiding_symm D q)
    (cartanBraiding_inv_mul_cancel D hq) hψq hψ' i j
  rw [bicharacter_eq_zpow_pairing D q hq ψq hψq j i] at hscalar
  have h₁ : k D q (-D.degreeTorus j) * negativeHalf D q a₁ * k D q w =
      q ^ D.pairing (wt i) (D.degreeTorus j) •
        negativeBorelMap D q (a₁ ⊗ₜ AddMonoidAlgebra.single (-D.degreeTorus j + w) 1) := by
    rw [k_mul_of_mem_gradedPiece _ (negativeHalf_mem_gradedPiece ha₁), wt_neg,
      show D.pairing (-(wt i)) = -(D.pairing (wt i)) from map_neg _ _, LinearMap.neg_apply,
      map_neg, neg_neg]
    simp [mul_assoc]
  have h₂ : negativeHalf D q a₂ * k D q w =
      negativeBorelMap D q (a₂ ⊗ₜ AddMonoidAlgebra.single w 1) := by
    simp
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    halfBraidedFlip_tmul_of_mem (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
      (cartanBraiding_inv_mul_cancel D hq) ψq ψ' hψq hψ' ha₁ ha₂, map_smul,
    negativeBorelComul_tmul_of_mem D hq ψ' hψ'
      (halfEquivInv_mem_halfGradedPiece _ _ _ ha₂), AlgEquiv.symm_apply_apply,
    LinearMap.mulRight_apply, Algebra.TensorProduct.tmul_mul_tmul, h₁, h₂,
    TensorProduct.map_tmul, TensorProduct.tmul_smul, LinearMap.mul'_apply,
    extRight_negativeBorelMap, borelPairing_positiveBorelEquiv_negativeBorelEquiv,
    borelPairingCoord_tmul, AddChar.addMonoidAlgebraBilinForm_single, one_mul, LinearMap.smul_apply,
    LinearEquiv.coe_toLinearMap, BraidedTensorProduct.ofLinearEquiv_symm_apply,
    BraidedTensorProduct.toTensorProduct_tmul, LinearMap.BilinForm.tensorDistrib_tmul,
    smul_eq_mul]
  by_cases hj : j = n
  · subst hj
    rw [AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv,
      beta_degreeTorus_right (hq := hq) (β := β) (hβr := hβr), zpow_neg, inv_inv]
    linear_combination (Bf x a₁ * Bf x' a₂ * (β y) w * (β y') w *
      q ^ D.pairing (wt j) y) * hscalar
  · rw [halfPairingWithNorms_eq_zero_of_mem_halfGradedPiece_of_ne _ _ _ (Ne.symm hj) hx' ha₂]
    ring

include hβr in
private theorem mul_left_homogeneous (x : H) (y : Y) {n : ι →₀ ℕ} {x' : H} (hx' : x' ∈ ℋ n)
    (y' : Y) (z : H) (w : Y) :
    borelPairing D hq γ β (positiveBorelEquiv hq (x ⊗ₜ AddMonoidAlgebra.single y 1) *
        positiveBorelEquiv hq (x' ⊗ₜ AddMonoidAlgebra.single y' 1))
        (negativeBorelEquiv hq (z ⊗ₜ AddMonoidAlgebra.single w 1)) =
      LinearMap.mul' K K (TensorProduct.map
        (borelPairing D hq γ β (positiveBorelEquiv hq (x' ⊗ₜ AddMonoidAlgebra.single y' 1)))
        (borelPairing D hq γ β (positiveBorelEquiv hq (x ⊗ₜ AddMonoidAlgebra.single y 1)))
        (Coalgebra.comul (R := K) (negativeBorelEquiv hq (z ⊗ₜ AddMonoidAlgebra.single w 1)))) := by
  have hcomul : comulAlgHom D q (negativeBorelMap D q (z ⊗ₜ AddMonoidAlgebra.single w 1)) =
      negativeBorelComul D hq ψ' hψ' (halfBraidedFlip (cartanBraiding_symm D q)
        (cartanBraiding_symm D q⁻¹) (cartanBraiding_inv_mul_cancel D hq) ψq ψ' hψq hψ'
          (halfComul (cartanBraiding D q) (cartanBraiding_symm D q) ψq hψq z)) *
          (k D q w ⊗ₜ[K] k D q w) := by
    simp [comulAlgHom_negativeHalf D hq ψ' hψ',
      halfComul_halfEquivInv (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
        (cartanBraiding_inv_mul_cancel D hq) ψq ψ' hψq hψ']
  have h := LinearMap.congr_fun
    (mul'_comp_map_extRight_negativeBorelComul hq γ β hβr x y hx' y' w)
    (halfComul (cartanBraiding D q) (cartanBraiding_symm D q) ψq hψq z)
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.mulRight_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
    BraidedTensorProduct.ofLinearEquiv_symm_apply] at h
  rw [map_comul, coe_negativeBorelEquiv_apply, hcomul, h, ← halfPairingWithNorms_mul_left,
    positiveBorelEquiv_mul hq x hx']
  simp only [map_smul, LinearMap.smul_apply, borelPairing_positiveBorelEquiv_negativeBorelEquiv,
    borelPairingCoord_tmul, AddChar.addMonoidAlgebraBilinForm_single, AddChar.map_add_eq_mul,
    mul_apply, smul_eq_mul]
  ring

include hβr in
/-- **A product in `B₊` pairs with the reversed coproduct of `B₋`.** -/
theorem borelPairing_mul_left (a a' : positiveBorel D q) (b : negativeBorel D q) :
    borelPairing D hq γ β (a * a') b =
      LinearMap.mul' K K (TensorProduct.map (borelPairing D hq γ β a') (borelPairing D hq γ β a)
        (Coalgebra.comul (R := K) b)) := by
  obtain ⟨v, rfl⟩ := (negativeBorelEquiv hq).surjective b
  obtain ⟨u, rfl⟩ := (positiveBorelEquiv hq).surjective a
  obtain ⟨u', rfl⟩ := (positiveBorelEquiv hq).surjective a'
  induction v using AddMonoidAlgebra.tmul_single_induction ℋ with
  | zero => simp
  | add v₁ v₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | smul c v h => simp only [map_smul, h]
  | tmul_single _ z _ w =>
  induction u using AddMonoidAlgebra.tmul_single_induction ℋ with
  | zero => simp
  | add u₁ u₂ h₁ h₂ =>
    simp only [map_add, add_mul, LinearMap.add_apply, TensorProduct.map_add_right, h₁, h₂]
  | smul c u h =>
    simp only [map_smul, smul_mul_assoc, LinearMap.smul_apply, TensorProduct.map_smul_right, h]
  | tmul_single _ x _ y =>
  induction u' using AddMonoidAlgebra.tmul_single_induction ℋ with
  | zero => simp
  | add u₁ u₂ h₁ h₂ =>
    simp only [map_add, mul_add, LinearMap.add_apply, TensorProduct.map_add_left, h₁, h₂]
  | smul c u h =>
    simp only [map_smul, mul_smul_comm, LinearMap.smul_apply, TensorProduct.map_smul_left, h]
  | tmul_single _ x' hx' y' => exact mul_left_homogeneous hq γ β hβr x y hx' y' z w

/-! ### The skew-Hopf pairing -/

include hβl hβr in
/-- **The Borel pairing is a skew-Hopf pairing** of `B₊` and `B₋`: `φ(E(x) K_y, F(z) K_w) =
B(x, z) β(y, w)` for a bicharacter `β` with `β(dᵢhᵢ, y) = q^(-⟨αᵢ, y⟩) = β(y, dᵢhᵢ)`. -/
def borelSkewHopfPairing : SkewHopfPairing K (positiveBorel D q) (negativeBorel D q) where
  toLinearMap := borelPairing D hq γ β
  one_left := borelPairing_one_left hq γ β
  one_right := borelPairing_one_right hq γ β
  mul_left := borelPairing_mul_left hq γ β hβr
  mul_right := borelPairing_mul_right hq γ β hβl

include hβl hβr in
@[simp]
theorem borelSkewHopfPairing_apply (a : positiveBorel D q) (b : negativeBorel D q) :
    borelSkewHopfPairing hq γ β hβl hβr a b = borelPairing D hq γ β a b :=
  (rfl)

end TauCeti.QuantizedEnvelopingAlgebra
