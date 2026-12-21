/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.SkewHopfPairing
public import TauCeti.QuantumGroups.HalfAlgebra.Hopf.InverseBraiding
public import TauCeti.QuantumGroups.HalfAlgebra.Hopf.Pairing
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Borel.NegativeCoproduct
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Borel.Triangular

import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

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
its values at `dᵢhᵢ` are forced when `γᵢ ≠ 0`, by pairing the relation
`K_y Eᵢ K_(-y) = q^⟨αᵢ, y⟩ Eᵢ` with `Fᵢ`; when `γᵢ = 0` that relation gives no condition. Such a `β`
need not exist over `K`: for `sl₂` with `Y = ℤϖ` and `h = 2ϖ`, the value
`β(ϖ, ϖ)` is a square root of `q⁻¹`. A toral form and a unit `t` with `t^N = q⁻¹` give one.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.toralPairing`: the bilinear extension of `β` to `K[Y]`.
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

/-! ### The toral pairing -/

section Toral

variable (β : AddChar Y (AddChar Y K))

/-- The bilinear extension `K[Y] × K[Y] → K` of a bicharacter `β`, `(e_y, e_w) ↦ β(y, w)`. -/
def toralPairing : LinearMap.BilinForm K (AddMonoidAlgebra K Y) :=
  Finsupp.linearCombination K (fun y => Finsupp.linearCombination K (fun w => β y w) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

@[simp]
theorem toralPairing_single (y w : Y) (a b : K) :
    toralPairing β (AddMonoidAlgebra.single y a) (AddMonoidAlgebra.single w b) =
      a * b * β y w := by
  simp [toralPairing, mul_assoc]

/-- Pairing with `e_0 = 1` on the left is the augmentation `e_w ↦ 1`. -/
theorem toralPairing_one_left (a : AddMonoidAlgebra K Y) :
    toralPairing β 1 a = AddMonoidAlgebra.lift K K Y 1 a := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single w c => simp [AddMonoidAlgebra.one_def]

/-- Pairing with `e_0 = 1` on the right is the augmentation `e_y ↦ 1`. -/
theorem toralPairing_one_right (a : AddMonoidAlgebra K Y) :
    toralPairing β a 1 = AddMonoidAlgebra.lift K K Y 1 a := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, LinearMap.add_apply, map_add, ha, hb]
  | single w c => simp [AddMonoidAlgebra.one_def]

end Toral

/-! ### The Borel pairing -/

variable (D : CartanDatum ι X Y) {q : K} (hq : q ≠ 0) (γ : ι → K) (β : AddChar Y (AddChar Y K))

local notation "H" => Half (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "Bf" => halfPairingWithNorms (cartanBraiding D q) (cartanBraiding_symm D q) γ

/-- The Borel pairing in coordinates: `(x ⊗ e_y, z ⊗ e_w) ↦ B(x, z) β(y, w)` on `f ⊗ K[Y]`. -/
def borelPairingCoord : LinearMap.BilinForm K (H ⊗[K] AddMonoidAlgebra K Y) :=
  LinearMap.BilinForm.tmul Bf (toralPairing β)

@[simp]
theorem borelPairingCoord_tmul (x z : H) (a b : AddMonoidAlgebra K Y) :
    borelPairingCoord D γ β (x ⊗ₜ a) (z ⊗ₜ b) = Bf x z * toralPairing β a b := by
  simp [borelPairingCoord, mul_comm]

/-- **The Borel pairing** `B₊ × B₋ → K`, `φ(E(x) K_y, F(z) K_w) = B(x, z) β(y, w)`. -/
def borelPairing : positiveBorel D q →ₗ[K] negativeBorel D q →ₗ[K] K :=
  (borelPairingCoord D γ β).compl₁₂ (positiveBorelEquiv hq).symm.toLinearMap
    (negativeBorelEquiv hq).symm.toLinearMap

/-- The Borel pairing in the coordinates `B₊ ≅ f ⊗ K[Y] ≅ B₋`. -/
theorem borelPairing_positiveBorelEquiv_negativeBorelEquiv (v w : H ⊗[K] AddMonoidAlgebra K Y) :
    borelPairing D hq γ β (positiveBorelEquiv hq v) (negativeBorelEquiv hq w) =
      borelPairingCoord D γ β v w := by
  simp [borelPairing]

variable {D}

private theorem counitAlgHom_positiveHalf (x : H) :
    counitAlgHom D q (positiveHalf D q x) =
      halfAugmentation (cartanBraiding D q) (cartanBraiding_symm D q) x := by
  have h : (counitAlgHom D q).comp (positiveHalf D q) =
      halfAugmentation (cartanBraiding D q) (cartanBraiding_symm D q) := by
    ext i
    simp
  exact DFunLike.congr_fun h x

private theorem counitAlgHom_negativeHalf (x : H) :
    counitAlgHom D q (negativeHalf D q x) =
      halfAugmentation (cartanBraiding D q) (cartanBraiding_symm D q) x := by
  have h : (counitAlgHom D q).comp (negativeHalf D q) =
      halfAugmentation (cartanBraiding D q) (cartanBraiding_symm D q) := by
    ext i
    simp
  exact DFunLike.congr_fun h x

private theorem counitAlgHom_torusAlgHom (a : AddMonoidAlgebra K Y) :
    counitAlgHom D q (torusAlgHom D q a) = AddMonoidAlgebra.lift K K Y 1 a := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | single w c => simp

private theorem positiveBorelEquiv_symm_one :
    (positiveBorelEquiv hq).symm 1 = (1 : H) ⊗ₜ (1 : AddMonoidAlgebra K Y) := by
  rw [LinearEquiv.symm_apply_eq]
  ext
  simp

private theorem negativeBorelEquiv_symm_one :
    (negativeBorelEquiv hq).symm 1 = (1 : H) ⊗ₜ (1 : AddMonoidAlgebra K Y) := by
  rw [LinearEquiv.symm_apply_eq]
  ext
  simp

/-- **Pairing with the unit of `B₊` is the counit of `B₋`.** -/
theorem borelPairing_one_left (b : negativeBorel D q) :
    borelPairing D hq γ β 1 b = Coalgebra.counit (R := K) b := by
  obtain ⟨w, rfl⟩ := (negativeBorelEquiv hq).surjective b
  rw [(isHopfSubalgebra_negativeBorel D q).counit_apply, coe_negativeBorelEquiv_apply,
    ← (positiveBorelEquiv hq).apply_symm_apply 1, positiveBorelEquiv_symm_one,
    borelPairing_positiveBorelEquiv_negativeBorelEquiv]
  induction w using TensorProduct.inductionOn with
  | tmul z a =>
    simp [counitAlgHom_negativeHalf, counitAlgHom_torusAlgHom, toralPairing_one_left]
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
    simp [counitAlgHom_positiveHalf, counitAlgHom_torusAlgHom, toralPairing_one_right]
  | add v w hv hw => simp only [map_add, LinearMap.add_apply, hv, hw]

/-! ### Values on generators -/

/-- `φ(Eᵢ, Fⱼ) = δᵢⱼ γᵢ`. -/
@[simp]
theorem borelPairing_e_f (i j : ι) :
    borelPairing D hq γ β ⟨e D q i, e_mem_positiveBorel D q i⟩
        ⟨f D q j, f_mem_negativeBorel D q j⟩ =
      if i = j then γ i else 0 := by
  simp [borelPairing, toralPairing_one_left]

/-- `φ(K_y, K_w) = β(y, w)`. -/
@[simp]
theorem borelPairing_k_k (y w : Y) :
    borelPairing D hq γ β ⟨k D q y, k_mem_positiveBorel D q y⟩
        ⟨k D q w, k_mem_negativeBorel D q w⟩ = β y w := by
  simp [borelPairing]

/-- `φ(Eᵢ, K_w) = 0`. -/
@[simp]
theorem borelPairing_e_k (i : ι) (w : Y) :
    borelPairing D hq γ β ⟨e D q i, e_mem_positiveBorel D q i⟩
        ⟨k D q w, k_mem_negativeBorel D q w⟩ = 0 := by
  simp [borelPairing]

/-- `φ(K_y, Fⱼ) = 0`. -/
@[simp]
theorem borelPairing_k_f (y : Y) (j : ι) :
    borelPairing D hq γ β ⟨k D q y, k_mem_positiveBorel D q y⟩
        ⟨f D q j, f_mem_negativeBorel D q j⟩ = 0 := by
  simp [borelPairing]

/-! ### Extending the pairing to `U` in one argument -/

/-- The opposite triangular decomposition `f ⊗ K[Y] ⊗ f ≃ U`, `x ⊗ a ⊗ z ↦ x(E) a(K) z(F)`. -/
private def oppositeTriangularEquiv : H ⊗[K] (AddMonoidAlgebra K Y ⊗[K] H) ≃ₗ[K] U :=
  LinearEquiv.ofBijective _ (oppositeTriangularMap_bijective hq)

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
      simp [oppositeTriangularEquiv]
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
  (borelPairingCoord D γ β).flip ((negativeBorelEquiv hq).symm b) ∘ₗ augThird (D := D) ∘ₗ
    (oppositeTriangularEquiv hq).symm.toLinearMap

/-- The functional `φ(a, ·)` extended to `U` through the triangular decomposition,
`x(F) a(K) z(E) ↦ ε(z) φ(a, F(x) a(K))`. -/
private def extRight (a : positiveBorel D q) : U →ₗ[K] K :=
  borelPairingCoord D γ β ((positiveBorelEquiv hq).symm a) ∘ₗ augThird (D := D) ∘ₗ
    (triangularEquiv hq).symm.toLinearMap

private theorem extLeft_comp_val (b : negativeBorel D q) :
    extLeft (hq := hq) (γ := γ) (β := β) b ∘ₗ (positiveBorel D q).val.toLinearMap =
      (borelPairing D hq γ β).flip b := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨v, rfl⟩ := (positiveBorelEquiv hq).surjective a
  obtain ⟨w, rfl⟩ := (negativeBorelEquiv hq).surjective b
  simp only [extLeft, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    Subalgebra.coe_val, coe_positiveBorelEquiv_apply, LinearEquiv.coe_toLinearMap,
    oppositeTriangularEquiv_symm_positiveBorelMap, LinearEquiv.symm_apply_apply,
    LinearMap.flip_apply, borelPairing_positiveBorelEquiv_negativeBorelEquiv]
  rfl

private theorem extRight_comp_val (a : positiveBorel D q) :
    extRight (hq := hq) (γ := γ) (β := β) a ∘ₗ (negativeBorel D q).val.toLinearMap =
      borelPairing D hq γ β a := by
  refine LinearMap.ext fun b => ?_
  obtain ⟨v, rfl⟩ := (positiveBorelEquiv hq).surjective a
  obtain ⟨w, rfl⟩ := (negativeBorelEquiv hq).surjective b
  simp only [extRight, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    Subalgebra.coe_val, coe_negativeBorelEquiv_apply, LinearEquiv.coe_toLinearMap,
    triangularEquiv_symm_negativeBorelMap, LinearEquiv.symm_apply_apply,
    borelPairing_positiveBorelEquiv_negativeBorelEquiv]

/-- The coproduct of `B₊` paired against `b ⊗ b'` is computed by the coproduct of `U`. -/
private theorem map_flip_comul (a : positiveBorel D q) (b b' : negativeBorel D q) :
    TensorProduct.map ((borelPairing D hq γ β).flip b) ((borelPairing D hq γ β).flip b')
        (Coalgebra.comul (R := K) a) =
      TensorProduct.map (extLeft (hq := hq) (γ := γ) (β := β) b)
        (extLeft (hq := hq) (γ := γ) (β := β) b')
        (comulAlgHom D q a) := by
  rw [← extLeft_comp_val, ← extLeft_comp_val, TensorProduct.map_comp, LinearMap.comp_apply,
    (isHopfSubalgebra_positiveBorel D q).comul_apply]
  have h := (isHopfSubalgebra_positiveBorel D q).map_val_comulAlgHom a
  rw [← AlgHom.coe_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq] at h
  rw [h, bialgebra_comul]
  rfl

/-- The coproduct of `B₋` paired against `a' ⊗ a` is computed by the coproduct of `U`. -/
private theorem map_comul (a a' : positiveBorel D q) (b : negativeBorel D q) :
    TensorProduct.map (borelPairing D hq γ β a') (borelPairing D hq γ β a)
        (Coalgebra.comul (R := K) b) =
      TensorProduct.map (extRight (hq := hq) (γ := γ) (β := β) a')
        (extRight (hq := hq) (γ := γ) (β := β) a)
        (comulAlgHom D q b) := by
  rw [← extRight_comp_val, ← extRight_comp_val, TensorProduct.map_comp, LinearMap.comp_apply,
    (isHopfSubalgebra_negativeBorel D q).comul_apply]
  have h := (isHopfSubalgebra_negativeBorel D q).map_val_comulAlgHom b
  rw [← AlgHom.coe_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq] at h
  rw [h, bialgebra_comul]
  rfl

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

/-- Products in `B₋` in coordinates: `F(z) K_w · F(z') K_w' = q^(-⟨|z'|, w⟩) F(z z') K_(w + w')`. -/
private theorem negativeBorelMap_mul {m : ι →₀ ℕ} (z : H) {z' : H}
    (hz' : z' ∈ halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q) m) (w w' : Y) :
    negativeBorelMap D q (z ⊗ₜ AddMonoidAlgebra.single w 1) *
        negativeBorelMap D q (z' ⊗ₜ AddMonoidAlgebra.single w' 1) =
      q ^ (-D.pairing (wt m) w) •
        negativeBorelMap D q ((z * z') ⊗ₜ AddMonoidAlgebra.single (w + w') 1) := by
  simp only [negativeBorelMap_tmul, torusAlgHom_single, one_smul, map_mul]
  rw [mul_assoc, ← mul_assoc (k D q w),
    k_mul_of_mem_gradedPiece w (negativeHalf_mem_gradedPiece hz'), wt_neg, map_neg,
    LinearMap.neg_apply, smul_mul_assoc, mul_smul_comm, mul_assoc, k_mul_k, mul_assoc]

/-- Products in `B₊` in coordinates: `E(x) K_y · E(x') K_y' = q^⟨|x'|, y⟩ E(x x') K_(y + y')`. -/
private theorem positiveBorelMap_mul {n : ι →₀ ℕ} (x : H) {x' : H}
    (hx' : x' ∈ halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q) n) (y y' : Y) :
    positiveBorelMap D q (x ⊗ₜ AddMonoidAlgebra.single y 1) *
        positiveBorelMap D q (x' ⊗ₜ AddMonoidAlgebra.single y' 1) =
      q ^ D.pairing (wt n) y •
        positiveBorelMap D q ((x * x') ⊗ₜ AddMonoidAlgebra.single (y + y') 1) := by
  simp only [positiveBorelMap_tmul, torusAlgHom_single, one_smul, map_mul]
  rw [mul_assoc, ← mul_assoc (k D q y),
    k_mul_of_mem_gradedPiece y (positiveHalf_mem_gradedPiece hx'), smul_mul_assoc,
    mul_smul_comm, mul_assoc, k_mul_k, mul_assoc]

/-! ### The coproduct of `B₊` against products in `B₋` -/

local notation "ℋ" => halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "ψq" => AddChar.finsuppBichar (cartanBraiding D q)
local notation "hψq" => AddChar.finsuppBichar_single_single (cartanBraiding D q)

variable (hβl : ∀ i y, β (D.simpleTorus i) y = q ^ (-D.pairing (D.root i) y))
variable (hβr : ∀ i y, β y (D.simpleTorus i) = q ^ (-D.pairing (D.root i) y))

private theorem extLeft_positiveBorelMap (b : negativeBorel D q) (v : H ⊗[K] AddMonoidAlgebra K Y) :
    extLeft (hq := hq) (γ := γ) (β := β) b (positiveBorelMap D q v) =
      borelPairing D hq γ β (positiveBorelEquiv hq v) b := by
  rw [← coe_positiveBorelEquiv_apply hq v]
  exact LinearMap.congr_fun (extLeft_comp_val hq γ β b) (positiveBorelEquiv hq v)

private theorem extRight_negativeBorelMap (a : positiveBorel D q)
    (v : H ⊗[K] AddMonoidAlgebra K Y) :
    extRight (hq := hq) (γ := γ) (β := β) a (negativeBorelMap D q v) =
      borelPairing D hq γ β a (negativeBorelEquiv hq v) := by
  rw [← coe_negativeBorelEquiv_apply hq v]
  exact LinearMap.congr_fun (extRight_comp_val hq γ β a) (negativeBorelEquiv hq v)

/-- `negativeBorelMap_mul` in `B₋`. -/
private theorem negativeBorelEquiv_mul (z : H) {m : ι →₀ ℕ} {z' : H} (hz' : z' ∈ ℋ m) (w w' : Y) :
    negativeBorelEquiv hq (z ⊗ₜ AddMonoidAlgebra.single w 1) *
        negativeBorelEquiv hq (z' ⊗ₜ AddMonoidAlgebra.single w' 1) =
      q ^ (-D.pairing (wt m) w) •
        negativeBorelEquiv hq ((z * z') ⊗ₜ AddMonoidAlgebra.single (w + w') 1) :=
  Subtype.ext (by
    rw [Subalgebra.coe_mul, SetLike.val_smul, coe_negativeBorelEquiv_apply,
      coe_negativeBorelEquiv_apply, coe_negativeBorelEquiv_apply, negativeBorelMap_mul z hz' w w'])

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
    toralPairing_single, one_mul, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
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
  rw [negativeBorelEquiv_mul hq z hz' w w', map_smul,
    borelPairing_positiveBorelEquiv_negativeBorelEquiv, borelPairingCoord_tmul,
    toralPairing_single, map_flip_comul, coe_positiveBorelEquiv_apply, positiveBorelMap_tmul,
    torusAlgHom_single, one_smul, map_mul (comulAlgHom D q), comulAlgHom_k,
    comulAlgHom_positiveHalf D q ψq hψq hq]
  have h := LinearMap.congr_fun
    (mul'_comp_map_extLeft_positiveBorelComul hq γ β y z hz' w w')
    (halfComul (cartanBraiding D q) (cartanBraiding_symm D q) ψq hψq x)
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.mulRight_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
    BraidedTensorProduct.ofLinearEquiv_symm_apply] at h
  rw [h, ← halfPairingWithNorms_mul_left, hsymm,
    ← beta_degreeTorus_left (hq := hq) (β := β) (hβl := hβl) m w,
    AddChar.map_add_eq_mul (β y) w w']
  simp only [smul_eq_mul]
  ring

omit [DecidableEq ι] in
private theorem single_eq_smul (y : Y) (c : K) :
    AddMonoidAlgebra.single y c = c • AddMonoidAlgebra.single y (1 : K) := by
  rw [AddMonoidAlgebra.smul_single', mul_one]

include hβl in
private theorem mul_right_single (x : H) (y : Y) (b b' : negativeBorel D q) :
    borelPairing D hq γ β (positiveBorelEquiv hq (x ⊗ₜ AddMonoidAlgebra.single y 1)) (b * b') =
      LinearMap.mul' K K (TensorProduct.map ((borelPairing D hq γ β).flip b)
        ((borelPairing D hq γ β).flip b')
        (Coalgebra.comul (R := K) (positiveBorelEquiv hq (x ⊗ₜ AddMonoidAlgebra.single y 1)))) := by
  obtain ⟨u, rfl⟩ := (negativeBorelEquiv hq).surjective b
  obtain ⟨u', rfl⟩ := (negativeBorelEquiv hq).surjective b'
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ h₁ h₂ =>
    simp only [map_add, add_mul, LinearMap.add_apply, TensorProduct.map_add_left, h₁, h₂]
  | tmul z a₀ =>
  induction a₀ using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ h₁ h₂ =>
    simp only [TensorProduct.tmul_add, map_add, add_mul, LinearMap.add_apply,
      TensorProduct.map_add_left, h₁, h₂]
  | single w c =>
  rw [single_eq_smul w c, TensorProduct.tmul_smul]
  simp only [map_smul, smul_mul_assoc, LinearMap.smul_apply, TensorProduct.map_smul_left]
  congr 1
  induction u' using TensorProduct.inductionOn with
  | add u₁ u₂ h₁ h₂ =>
    simp only [map_add, mul_add, TensorProduct.map_add_right, LinearMap.add_apply, h₁, h₂]
  | tmul z' a₀ =>
  induction a₀ using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ h₁ h₂ =>
    simp only [TensorProduct.tmul_add, map_add, mul_add, TensorProduct.map_add_right,
      LinearMap.add_apply, h₁, h₂]
  | single w' c' =>
  rw [single_eq_smul w' c', TensorProduct.tmul_smul]
  simp only [map_smul, mul_smul_comm, TensorProduct.map_smul_right, LinearMap.smul_apply]
  congr 1
  induction z' using DirectSum.Decomposition.inductionOn ℋ with
  | zero => simp
  | homogeneous z' => exact mul_right_homogeneous hq γ β hβl x y z z'.property w w'
  | add z₁ z₂ h₁ h₂ =>
    simp only [TensorProduct.add_tmul, map_add, mul_add, TensorProduct.map_add_right,
      LinearMap.add_apply, h₁, h₂]

include hβl in
/-- **A product in `B₋` pairs with the coproduct of `B₊`.** -/
theorem borelPairing_mul_right (a : positiveBorel D q) (b b' : negativeBorel D q) :
    borelPairing D hq γ β a (b * b') =
      LinearMap.mul' K K (TensorProduct.map ((borelPairing D hq γ β).flip b)
        ((borelPairing D hq γ β).flip b') (Coalgebra.comul (R := K) a)) := by
  obtain ⟨v, rfl⟩ := (positiveBorelEquiv hq).surjective a
  induction v using TensorProduct.inductionOn with
  | add v₁ v₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul x a₀ =>
  induction a₀ using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, h₁, h₂]
  | single y c =>
  rw [single_eq_smul y c, TensorProduct.tmul_smul]
  simp only [map_smul, LinearMap.smul_apply, mul_right_single hq γ β hβl]

/-! ### The coproduct of `B₋` against products in `B₊` -/

local notation "χ'" => cartanBraiding D q⁻¹
local notation "ψ'" => AddChar.finsuppBichar (cartanBraiding D q⁻¹)
local notation "hψ'" => AddChar.finsuppBichar_single_single (cartanBraiding D q⁻¹)
local notation "ε" => halfEquivInv (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
  (cartanBraiding_inv_mul_cancel D hq)

/-- `positiveBorelMap_mul` in `B₊`. -/
private theorem positiveBorelEquiv_mul (x : H) {n : ι →₀ ℕ} {x' : H} (hx' : x' ∈ ℋ n) (y y' : Y) :
    positiveBorelEquiv hq (x ⊗ₜ AddMonoidAlgebra.single y 1) *
        positiveBorelEquiv hq (x' ⊗ₜ AddMonoidAlgebra.single y' 1) =
      q ^ D.pairing (wt n) y •
        positiveBorelEquiv hq ((x * x') ⊗ₜ AddMonoidAlgebra.single (y + y') 1) :=
  Subtype.ext (by
    rw [Subalgebra.coe_mul, SetLike.val_smul, coe_positiveBorelEquiv_apply,
      coe_positiveBorelEquiv_apply, coe_positiveBorelEquiv_apply, positiveBorelMap_mul x hx' y y'])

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
    borelPairingCoord_tmul, toralPairing_single, one_mul, LinearMap.smul_apply,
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
  rw [positiveBorelEquiv_mul hq x hx' y y', map_smul, LinearMap.smul_apply,
    borelPairing_positiveBorelEquiv_negativeBorelEquiv,
    borelPairingCoord_tmul, toralPairing_single, map_comul, coe_negativeBorelEquiv_apply,
    negativeBorelMap_tmul, torusAlgHom_single, one_smul, map_mul (comulAlgHom D q), comulAlgHom_k,
    comulAlgHom_negativeHalf D hq ψ' hψ',
    halfComul_halfEquivInv (cartanBraiding_symm D q) (cartanBraiding_symm D q⁻¹)
      (cartanBraiding_inv_mul_cancel D hq) ψq ψ' hψq hψ']
  have h := LinearMap.congr_fun
    (mul'_comp_map_extRight_negativeBorelComul hq γ β hβr x y hx' y' w)
    (halfComul (cartanBraiding D q) (cartanBraiding_symm D q) ψq hψq z)
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.mulRight_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
    BraidedTensorProduct.ofLinearEquiv_symm_apply] at h
  rw [h, ← halfPairingWithNorms_mul_left, AddChar.map_add_eq_mul, mul_apply]
  simp only [smul_eq_mul]
  ring

include hβr in
private theorem mul_left_single (a a' : positiveBorel D q) (z : H) (w : Y) :
    borelPairing D hq γ β (a * a') (negativeBorelEquiv hq (z ⊗ₜ AddMonoidAlgebra.single w 1)) =
      LinearMap.mul' K K (TensorProduct.map (borelPairing D hq γ β a') (borelPairing D hq γ β a)
        (Coalgebra.comul (R := K) (negativeBorelEquiv hq (z ⊗ₜ AddMonoidAlgebra.single w 1)))) := by
  obtain ⟨u, rfl⟩ := (positiveBorelEquiv hq).surjective a
  obtain ⟨u', rfl⟩ := (positiveBorelEquiv hq).surjective a'
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ h₁ h₂ =>
    simp only [map_add, add_mul, LinearMap.add_apply, TensorProduct.map_add_right, h₁, h₂]
  | tmul x a₀ =>
  induction a₀ using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ h₁ h₂ =>
    simp only [TensorProduct.tmul_add, map_add, add_mul, LinearMap.add_apply,
      TensorProduct.map_add_right, h₁, h₂]
  | single y c =>
  rw [single_eq_smul y c, TensorProduct.tmul_smul]
  simp only [map_smul, smul_mul_assoc, LinearMap.smul_apply, TensorProduct.map_smul_right]
  congr 1
  induction u' using TensorProduct.inductionOn with
  | add u₁ u₂ h₁ h₂ =>
    simp only [map_add, mul_add, LinearMap.add_apply, TensorProduct.map_add_left, h₁, h₂]
  | tmul x' a₀ =>
  induction a₀ using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ h₁ h₂ =>
    simp only [TensorProduct.tmul_add, map_add, mul_add, LinearMap.add_apply,
      TensorProduct.map_add_left, h₁, h₂]
  | single y' c' =>
  rw [single_eq_smul y' c', TensorProduct.tmul_smul]
  simp only [map_smul, mul_smul_comm, LinearMap.smul_apply, TensorProduct.map_smul_left]
  congr 1
  induction x' using DirectSum.Decomposition.inductionOn ℋ with
  | zero => simp
  | homogeneous x' => exact mul_left_homogeneous hq γ β hβr x y x'.property y' z w
  | add x₁ x₂ h₁ h₂ =>
    simp only [TensorProduct.add_tmul, map_add, mul_add, LinearMap.add_apply,
      TensorProduct.map_add_left, h₁, h₂]

include hβr in
/-- **A product in `B₊` pairs with the reversed coproduct of `B₋`.** -/
theorem borelPairing_mul_left (a a' : positiveBorel D q) (b : negativeBorel D q) :
    borelPairing D hq γ β (a * a') b =
      LinearMap.mul' K K (TensorProduct.map (borelPairing D hq γ β a') (borelPairing D hq γ β a)
        (Coalgebra.comul (R := K) b)) := by
  obtain ⟨v, rfl⟩ := (negativeBorelEquiv hq).surjective b
  induction v using TensorProduct.inductionOn with
  | add v₁ v₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul z a₀ =>
  induction a₀ using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
  | single w c =>
  rw [single_eq_smul w c, TensorProduct.tmul_smul]
  simp only [map_smul, mul_left_single hq γ β hβr]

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
    borelSkewHopfPairing hq γ β hβl hβr a b = borelPairing D hq γ β a b := by
  rw [borelSkewHopfPairing]; rfl

end TauCeti.QuantizedEnvelopingAlgebra
