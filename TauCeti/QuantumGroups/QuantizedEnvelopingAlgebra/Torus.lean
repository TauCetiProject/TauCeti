/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.QuantumGroups.HalfAlgebra.Serre
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Hopf

import TauCeti.Algebra.FreeAlgebra
import TauCeti.Algebra.Group.Semiconj

/-!
# Linear independence of the full torus

Let `D` be a symmetrizable Cartan datum, `q` an element of a field `K`, and
`U = QuantizedEnvelopingAlgebra D q`. This file proves that the toral generators `K_y`, `y ∈ Y`,
are linearly independent in `U`, so the subalgebra they span is the group algebra `K[Y]`,
whenever `q = 0` or the Serre quantum factorials `[1 - aᵢⱼ]_(qᵢ)!`, `i ≠ j`, are nonzero.
The representation below is constructed for `q ≠ 0` and nonzero Serre quantum factorials.

The proof constructs a representation of `U` on `M = f ⊗ K[Y]`, realized as `Y →₀ f`, where
`f = Half χ` is the half algebra for the bicharacter `χ = cartanBraiding D q`. Writing
`x ⊗ e_w` for `Finsupp.single w x` and `sᵧ` for the diagonal scaling `θⱼ ↦ q^(-⟨αⱼ, y⟩) θⱼ`:

* `K_y (x ⊗ e_w) = sᵧ x ⊗ e_(w + y)`;
* `Fⱼ (x ⊗ e_w) = θⱼ x ⊗ e_w`;
* `Eᵢ (x ⊗ e_w) = (sᵢ Lᵢ x ⊗ e_(w + dᵢhᵢ) - Rᵢ x ⊗ e_(w - dᵢhᵢ)) / (qᵢ - qᵢ⁻¹)`, with `Lᵢ`, `Rᵢ`
  the left and right skew derivatives of `f` and `sᵢ = s_(dᵢhᵢ)`.

This is the module `f⁻ ⊗ K[Y]` on which `Eᵢ` acts through the commutator formula
`[Eᵢ, x⁻] = (Kᵢ Lᵢ(x)⁻ - Rᵢ(x)⁻ Kᵢ⁻¹) / (qᵢ - qᵢ⁻¹)`. The torus and mixed relations follow from
the skew Leibniz rules, and the negative Serre relations from the Serre elements lying in the
radical. For the positive Serre relations, the same commutator formula for words in the `Eᵢ`
(`TauCeti.lift_mul_sub_mul_lift`) shows that the Serre combination of the `Eᵢ` commutes with
every `Fⱼ`, because both skew derivatives kill the Serre elements; it also kills the vectors
`1 ⊗ e_w`, which generate `M` under the `Fⱼ`. Since `K_y (1 ⊗ e_0) = 1 ⊗ e_y`, the `K_y` act
linearly independently. At `q = 0` every `Eᵢ`, `Fᵢ` vanishes and `K_y ↦ e_y` already defines a
representation on `K[Y]`.

The argument does not use the triangular decomposition, nor the equality of the Serre ideal with
the radical of the form.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.halfTorusRep`: the representation of `U` on `Y →₀ f`.
* `TauCeti.QuantizedEnvelopingAlgebra.torusAlgHom`: the algebra map `K[Y] → U`, `e_y ↦ K_y`.
* `TauCeti.QuantizedEnvelopingAlgebra.torusBialgHom`: the same map as a bialgebra map, for nonzero
  Serre quantum factorials.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.linearIndependent_k`: the `K_y`, `y ∈ Y`, are linearly
  independent, whenever `q = 0` or the Serre quantum factorials are nonzero.
* `TauCeti.QuantizedEnvelopingAlgebra.torusAlgHom_injective`: `K[Y] → U` is injective, under the
  same condition.
* `TauCeti.QuantizedEnvelopingAlgebra.range_torusAlgHom`: its image is the subalgebra `U⁰` generated
  by the toral generators.
* `TauCeti.QuantizedEnvelopingAlgebra.torusBialgHom_injective`,
  `TauCeti.QuantizedEnvelopingAlgebra.antipode_torusAlgHom`: for nonzero Serre quantum factorials,
  `K[Y] → U` is an injective map of Hopf algebras, so `U⁰ ≅ K[Y]` as Hopf algebras: each `K_y` is
  group-like and `S(K_y) = K_(-y)`.
* `TauCeti.QuantizedEnvelopingAlgebra.torusAlgHom_bijective_of_isEmpty`: for a datum without simple
  roots, `K[Y] → U` is bijective.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Proposition 3.1.6 and §3.2.
* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), Lemma 4.15 and Proposition 4.14.
* S. Lentner, *Quantum groups and Nichols algebras acting on conformal field theories*, Adv. Math.
  268 (2015), 247--316, Theorem 3.3.
-/

public section

noncomputable section

namespace TauCeti

open FreeAlgebra

namespace QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
  (D : CartanDatum ι X Y) (q : K)

/-! ### The representation on `Y →₀ f` -/

section HalfTorus

variable [DecidableEq ι]

/-- The representation space `f ⊗ K[Y]` of the toral representation, realized as `Y →₀ f` for the
half algebra `f` of the bicharacter `cartanBraiding D q`. -/
abbrev HalfTorusModule : Type _ := Y →₀ Half (cartanBraiding D q) (cartanBraiding_symm D q)

/-- The operator `K_y (x ⊗ e_w) = sᵧ x ⊗ e_(w + y)`. -/
def halfTorusK (y : Y) : Module.End K (HalfTorusModule D q) :=
  Finsupp.lmapDomain _ K (· + y) ∘ₗ
    Finsupp.mapRange.linearMap
      (halfScale _ (cartanBraiding_symm D q) (torusScale D q y)).toLinearMap

/-- The operator `Fⱼ (x ⊗ e_w) = θⱼ x ⊗ e_w`. -/
def halfTorusF (j : ι) : Module.End K (HalfTorusModule D q) :=
  Finsupp.mapRange.linearMap
    (LinearMap.mulLeft K (halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) j))

/-- The operator `Eᵢ (x ⊗ e_w) = (sᵢ Lᵢ x ⊗ e_(w + dᵢhᵢ) - Rᵢ x ⊗ e_(w - dᵢhᵢ)) / (qᵢ - qᵢ⁻¹)`. -/
def halfTorusE (i : ι) : Module.End K (HalfTorusModule D q) :=
  (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
    (halfTorusK D q (D.simpleTorus i) ∘ₗ
        Finsupp.mapRange.linearMap (halfRemove _ (cartanBraiding_symm D q) i).toLinearMap -
      Finsupp.lmapDomain _ K (· - D.simpleTorus i) ∘ₗ
        Finsupp.mapRange.linearMap (halfRemoveRight _ (cartanBraiding_symm D q) i))

@[simp]
theorem halfTorusK_single (y w : Y) (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    halfTorusK D q y (Finsupp.single w x) =
      Finsupp.single (w + y) (halfScale _ (cartanBraiding_symm D q) (torusScale D q y) x) := by
  simp [halfTorusK]

@[simp]
theorem halfTorusF_single (j : ι) (w : Y)
    (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    halfTorusF D q j (Finsupp.single w x) =
      Finsupp.single w (halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) j * x) := by
  simp [halfTorusF]

theorem halfTorusE_single (i : ι) (w : Y)
    (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    halfTorusE D q i (Finsupp.single w x) =
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
        (Finsupp.single (w + D.simpleTorus i) (halfScale _ (cartanBraiding_symm D q)
            (torusScale D q (D.simpleTorus i)) (halfRemove _ (cartanBraiding_symm D q) i x)) -
          Finsupp.single (w - D.simpleTorus i)
            (halfRemoveRight _ (cartanBraiding_symm D q) i x)) := by
  simp [halfTorusE]

/-- At `q = 0` the factor `(qᵢ - qᵢ⁻¹)⁻¹` is `0⁻¹ = 0`, so every `Eᵢ` acts by zero. -/
@[simp]
theorem halfTorusE_zero (i : ι) : halfTorusE D (0 : K) i = 0 := by
  simp [halfTorusE, zero_pow (D.symmetrizer_pos i).ne']

/-! ### The torus and mixed relations -/

variable {q}

private theorem halfScale_torusScale_conj (hq : q ≠ 0) (y : Y) (c : ι → K)
    (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    halfScale _ _ (torusScale D q y) (halfScale _ _ c (halfScale _ _ (torusScale D q (-y)) x)) =
      halfScale _ _ c x := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, halfScale_comp_halfScale,
    halfScale_comp_halfScale, mul_assoc, mul_left_comm, ← torusScale_add D hq, add_neg_cancel,
    torusScale_zero, mul_one]

private theorem halfScale_torusScale_neg (hq : q ≠ 0) (y : Y)
    (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    halfScale _ _ (torusScale D q y) (halfScale _ _ (torusScale D q (-y)) x) = x := by
  simpa using halfScale_torusScale_conj D hq y 1 x

/-- `K_0 = 1` on `Y →₀ f`. -/
theorem halfTorusK_zero : halfTorusK D q 0 = 1 := by
  ext w x
  simp

/-- `K_y K_z = K_(y + z)` on `Y →₀ f`. -/
theorem halfTorusK_mul_halfTorusK (hq : q ≠ 0) (y z : Y) :
    halfTorusK D q y * halfTorusK D q z = halfTorusK D q (y + z) := by
  ext w x
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp,
    halfTorusK_single, torusScale_add D hq, ← halfScale_comp_halfScale, AlgHom.comp_apply,
    add_assoc, add_comm z y]

/-- `K_y Eᵢ K_(-y) = q^⟨αᵢ, y⟩ Eᵢ` on `Y →₀ f`: the skew derivatives lower the degree by `αᵢ`. -/
theorem halfTorusK_mul_halfTorusE_mul_halfTorusK_neg (y : Y) (i : ι) :
    halfTorusK D q y * halfTorusE D q i * halfTorusK D q (-y) =
      q ^ D.pairing (D.root i) y • halfTorusE D q i := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  ext w x
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp,
    halfTorusK_single, halfTorusE_single, LinearMap.smul_apply, map_smul, map_sub,
    halfRemove_halfScale, halfRemoveRight_halfScale, halfScale_torusScale_conj D hq,
    halfScale_torusScale_neg D hq, torusScale_apply, map_neg, neg_neg, Finsupp.smul_single,
    smul_sub, smul_smul, mul_comm]
  congr 3 <;> abel

/-- `K_y Fⱼ K_(-y) = q^(-⟨αⱼ, y⟩) Fⱼ` on `Y →₀ f`. -/
theorem halfTorusK_mul_halfTorusF_mul_halfTorusK_neg (hq : q ≠ 0) (y : Y) (j : ι) :
    halfTorusK D q y * halfTorusF D q j * halfTorusK D q (-y) =
      q ^ (-D.pairing (D.root j) y) • halfTorusF D q j := by
  ext w x
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp,
    halfTorusK_single, halfTorusF_single, LinearMap.smul_apply, map_mul, halfScale_generator,
    halfScale_torusScale_neg D hq, torusScale_apply, Finsupp.smul_single, smul_mul_assoc,
    neg_add_cancel_right]

/-- The mixed relation `Eᵢ Fⱼ - Fⱼ Eᵢ = δᵢⱼ (Kᵢ - Kᵢ⁻¹) / (qᵢ - qᵢ⁻¹)` on `Y →₀ f`, from the skew
Leibniz rules `Lᵢ (θⱼ x) = δᵢⱼ x + χ i j θⱼ Lᵢ x` and `Rᵢ (θⱼ x) = θⱼ Rᵢ x + δᵢⱼ (χ i · x)`. -/
theorem halfTorusE_mul_halfTorusF_sub_halfTorusF_mul_halfTorusE (i j : ι) :
    halfTorusE D q i * halfTorusF D q j - halfTorusF D q j * halfTorusE D q i =
      if i = j then
        (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
          (halfTorusK D q (D.simpleTorus i) - halfTorusK D q (-D.simpleTorus i))
      else 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp only [halfTorusE_zero, zero_mul, mul_zero, zero_pow (D.symmetrizer_pos i).ne', inv_zero,
      sub_zero, zero_smul, ite_self]
    exact sub_self (0 : Module.End K (HalfTorusModule D (0 : K)))
  have hχ : ∀ x, halfScale _ _ (torusScale D q (D.simpleTorus i))
      (cartanBraiding D q i j • halfGenerator _ (cartanBraiding_symm D q) j * x) =
        halfGenerator _ _ j * halfScale _ _ (torusScale D q (D.simpleTorus i)) x := fun x => by
    rw [map_mul, map_smul, halfScale_generator, smul_smul, ← Pi.mul_apply _ _ j,
      cartanBraiding_mul_torusScale_simpleTorus D hq, Pi.one_apply, one_smul]
  refine Finsupp.lhom_ext fun w x => ?_
  simp only [mul_apply_eq_comp,
    LinearMap.sub_apply, halfTorusF_single, halfTorusE_single, SigmaDerivation.leibniz,
    halfScale_generator, halfRemove_generator, halfRemoveRight_mul, halfRemoveRight_generator,
    map_add, hχ, map_smul, map_sub, halfTorusF_single, Finsupp.single_add, smul_sub]
  split_ifs with hij
  · subst hij
    simp only [one_mul, LinearMap.smul_apply, LinearMap.sub_apply, halfTorusK_single,
      torusScale_neg_simpleTorus, sub_eq_add_neg]
    module
  · simp only [zero_mul, map_zero, Finsupp.single_zero, add_zero, LinearMap.zero_apply]
    module

/-! ### The Serre relations -/

/-- A word `x` in the `Fⱼ` acts on `Y →₀ f` by left multiplication with its class in `f`. -/
theorem lift_halfTorusF_single (x : FreeAlgebra K ι) (w : Y)
    (v : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    FreeAlgebra.lift K (halfTorusF D q) x (Finsupp.single w v) =
      Finsupp.single w (halfMk _ (cartanBraiding_symm D q) x * v) := by
  induction x using FreeAlgebra.induction generalizing v with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one, Finsupp.smul_single]
  | grade1 j => simp [halfMk_ι]
  | mul x y hx hy => simp [mul_apply_eq_comp, hy, hx, mul_assoc]
  | add x y hx hy => simp [hx, hy, add_mul]

/-- If `[1 - aᵢⱼ]_(qᵢ)! ≠ 0`, the negative Serre relation for `i ≠ j` holds on `Y →₀ f`, because
the Serre element vanishes in `f`. -/
theorem serreSum_halfTorusF {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    serreSum D q (halfTorusF D q) i j = 0 := by
  rw [← lift_serreSum_ι]
  refine Finsupp.lhom_ext fun w v => ?_
  rw [lift_halfTorusF_single, map_serreSum]
  simp only [halfMk_ι, serreSum_halfGenerator_eq_zero D q hij hfac, zero_mul, Finsupp.single_zero,
    LinearMap.zero_apply]

/-- A word `x` in the `Eᵢ` acts on the vector `1 ⊗ e_w` by its constant term. -/
theorem lift_halfTorusE_single_one (x : FreeAlgebra K ι) (w : Y) :
    FreeAlgebra.lift K (halfTorusE D q) x (Finsupp.single w 1) =
      algebraMapInv x • Finsupp.single w 1 := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 i => simp [halfTorusE_single, algebraMapInv_ι]
  | mul x y hx hy =>
    rw [map_mul, mul_apply_eq_comp, hy, map_smul, hx, smul_smul, map_mul, mul_comm]
  | add x y hx hy => simp [hx, hy, add_smul]

/-- `Kₖ Eᵢ = χ k i Eᵢ Kₖ` on `Y →₀ f`. -/
theorem halfTorusK_simpleTorus_mul_halfTorusE (k i : ι) :
    halfTorusK D q (D.simpleTorus k) * halfTorusE D q i =
      cartanBraiding D q k i • (halfTorusE D q i * halfTorusK D q (D.simpleTorus k)) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have h := congrArg (· * halfTorusK D q (D.simpleTorus k))
    (halfTorusK_mul_halfTorusE_mul_halfTorusK_neg D (D.simpleTorus k) i)
  simp only [mul_assoc, halfTorusK_mul_halfTorusK D hq, neg_add_cancel, halfTorusK_zero,
    mul_one, smul_mul_assoc] at h
  rw [h, zpow_pairing_simpleTorus, cartanBraiding_apply]

/-- `Eᵢ Kₖ⁻¹ = χ k i Kₖ⁻¹ Eᵢ` on `Y →₀ f`. -/
theorem halfTorusE_mul_halfTorusK_neg_simpleTorus (k i : ι) :
    halfTorusE D q i * halfTorusK D q (-D.simpleTorus k) =
      cartanBraiding D q k i • (halfTorusK D q (-D.simpleTorus k) * halfTorusE D q i) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have h := congrArg (halfTorusK D q (-D.simpleTorus k) * ·)
    (halfTorusK_mul_halfTorusE_mul_halfTorusK_neg D (D.simpleTorus k) i)
  simp only [← mul_assoc, halfTorusK_mul_halfTorusK D hq, neg_add_cancel, halfTorusK_zero,
    one_mul, mul_smul_comm] at h
  rw [h, zpow_pairing_simpleTorus, cartanBraiding_apply]

/-- If `[1 - aᵢⱼ]_(qᵢ)! ≠ 0`, the Serre combination of the `Eᵢ` for `i ≠ j` commutes with every
`Fₖ`, since both skew derivatives kill the Serre element. -/
private theorem commute_serreSum_halfTorusE_halfTorusF {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) (k : ι) :
    Commute (serreSum D q (halfTorusE D q) i j) (halfTorusF D q k) := by
  have h := lift_mul_sub_mul_lift (cartanBraiding D q) (e := halfTorusE D q) (k := k)
    (f := halfTorusF D q k) (c := (q ^ D.symmetrizer k - (q ^ D.symmetrizer k)⁻¹)⁻¹)
    (halfTorusK_simpleTorus_mul_halfTorusE D k) (halfTorusE_mul_halfTorusK_neg_simpleTorus D k)
    (fun l => by
      rw [halfTorusE_mul_halfTorusF_sub_halfTorusF_mul_halfTorusE D]
      by_cases hl : l = k
      · subst hl; simp
      · simp [hl, Ne.symm hl])
    (serreSum D q (FreeAlgebra.ι K) i j)
  rw [freeRemove_serreSum D q hij hfac, freeRemoveRight_serreSum D q hij hfac] at h
  simpa [sub_eq_zero, Commute, SemiconjBy] using h

/-- If `[1 - aᵢⱼ]_(qᵢ)! ≠ 0`, the positive Serre relation for `i ≠ j` holds on `Y →₀ f`: the
Serre combination of the `Eᵢ` commutes with every word in the `Fⱼ` and kills the vectors
`1 ⊗ e_w`. -/
theorem serreSum_halfTorusE {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    serreSum D q (halfTorusE D q) i j = 0 := by
  have hcomm (x : FreeAlgebra K ι) :
      Commute (serreSum D q (halfTorusE D q) i j) (FreeAlgebra.lift K (halfTorusF D q) x) := by
    induction x using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right r _
    | grade1 k => simpa using commute_serreSum_halfTorusE_halfTorusF D hij hfac k
    | mul x y hx hy => rw [map_mul]; exact hx.mul_right hy
    | add x y hx hy => rw [map_add]; exact hx.add_right hy
  refine Finsupp.lhom_ext fun w v => ?_
  obtain ⟨x, rfl⟩ := halfMk_surjective _ (cartanBraiding_symm D q) v
  have hv : Finsupp.single w (halfMk _ (cartanBraiding_symm D q) x) =
      FreeAlgebra.lift K (halfTorusF D q) x (Finsupp.single w 1) := by
    rw [lift_halfTorusF_single, mul_one]
  have h0 : algebraMapInv (serreSum D q (FreeAlgebra.ι K) i j) = 0 := by
    simp [serreSum_def, quantumDividedPower_def, algebraMapInv_ι]
  rw [hv, LinearMap.zero_apply]
  refine SemiconjBy.apply_eq_zero (hcomm x).symm ?_
  rw [← lift_serreSum_ι, lift_halfTorusE_single_one, h0, zero_smul]

/-! ### The representation and the independence of the torus -/

/-- The operators `Eᵢ`, `Fⱼ`, `K_y` on `Y →₀ f` satisfy the defining relations of
`QuantizedEnvelopingAlgebra D q`, for `q ≠ 0` and nonzero Serre quantum factorials. -/
def halfTorusTuple (hq : q ≠ 0)
    (hserre : ∀ i j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    GeneratorTuple D q (Module.End K (HalfTorusModule D q)) where
  e := halfTorusE D q
  f := halfTorusF D q
  k := halfTorusK D q
  k_zero := halfTorusK_zero D
  k_mul_k := halfTorusK_mul_halfTorusK D hq
  conjugate_e := halfTorusK_mul_halfTorusE_mul_halfTorusK_neg D
  conjugate_f := halfTorusK_mul_halfTorusF_mul_halfTorusK_neg D hq
  commutator_self i := by simp [halfTorusE_mul_halfTorusF_sub_halfTorusF_mul_halfTorusE D]
  commutator_ne hij := by simp [halfTorusE_mul_halfTorusF_sub_halfTorusF_mul_halfTorusE D, hij]
  serre_e hij := serreSum_halfTorusE D hij (hserre _ _ hij)
  serre_f hij := serreSum_halfTorusF D hij (hserre _ _ hij)

/-- For `q ≠ 0` and nonzero Serre quantum factorials, the representation of
`QuantizedEnvelopingAlgebra D q` on `f ⊗ K[Y] = Y →₀ f` in which `Fⱼ` multiplies by `θⱼ`, `K_y`
shifts and scales, and `Eᵢ` acts by the skew derivatives. -/
def halfTorusRep (hq : q ≠ 0)
    (hserre : ∀ i j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    QuantizedEnvelopingAlgebra D q →ₐ[K] Module.End K (HalfTorusModule D q) :=
  lift (halfTorusTuple D hq hserre)

@[simp]
theorem halfTorusRep_e (hq : q ≠ 0)
    (hserre : ∀ i j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)
    (i : ι) : halfTorusRep D hq hserre (e D q i) = halfTorusE D q i :=
  lift_e _ i

@[simp]
theorem halfTorusRep_f (hq : q ≠ 0)
    (hserre : ∀ i j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)
    (j : ι) : halfTorusRep D hq hserre (f D q j) = halfTorusF D q j :=
  lift_f _ j

@[simp]
theorem halfTorusRep_k (hq : q ≠ 0)
    (hserre : ∀ i j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)
    (y : Y) : halfTorusRep D hq hserre (k D q y) = halfTorusK D q y :=
  lift_k _ y

end HalfTorus

/-! ### Independence of the torus -/

/-- At `q = 0` the assignment `Eᵢ, Fᵢ ↦ 0`, `K_y ↦ e_y` defines a representation on `K[Y]`,
realized as `Y →₀ K` with `K_y` acting by translation. -/
private def zeroTuple (D : CartanDatum ι X Y) :
    GeneratorTuple D (0 : K) (Module.End K (Y →₀ K)) where
  e _ := 0
  f _ := 0
  k y := Finsupp.lmapDomain K K (· + y)
  k_zero := by ext; simp
  k_mul_k y z := by ext; simp [add_assoc, add_comm z y]
  conjugate_e _ _ := by simp
  conjugate_f _ _ := by simp
  commutator_self i := by simp [zero_pow (D.symmetrizer_pos i).ne']
  commutator_ne _ := by simp
  serre_e _ := by simp [serreSum_def]
  serre_f _ := by simp [serreSum_def]

/-- **Linear independence of the full torus.** If `q = 0`, or the Serre quantum factorials
`[1 - aᵢⱼ]_(qᵢ)!`, `i ≠ j`, are nonzero, the toral generators `K_y`, `y ∈ Y`, of
`QuantizedEnvelopingAlgebra D q` are linearly independent. It holds for every `Y`, with no
splitting along the coroots. -/
theorem linearIndependent_k
    (hserre : q ≠ 0 → ∀ i j, i ≠ j →
      quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    LinearIndependent K (k D q) := by
  classical
  rcases eq_or_ne q 0 with rfl | hq
  · refine LinearIndependent.of_comp (LinearMap.applyₗ (Finsupp.single (0 : Y) (1 : K)) ∘ₗ
      (lift (zeroTuple (K := K) D)).toLinearMap) ?_
    convert Finsupp.linearIndependent_single_one K Y using 1
    ext y
    simp [zeroTuple]
  · refine LinearIndependent.of_comp
      (Finsupp.mapRange.linearMap (halfAugmentation _ (cartanBraiding_symm D q)).toLinearMap ∘ₗ
        LinearMap.applyₗ (Finsupp.single (0 : Y) 1) ∘ₗ
          (halfTorusRep D hq (hserre hq)).toLinearMap) ?_
    convert Finsupp.linearIndependent_single_one K Y using 1
    ext y
    simp

/-- The algebra map `K[Y] → QuantizedEnvelopingAlgebra D q` sending `e_y` to `K_y`. Its image is
the subalgebra `U⁰` spanned by the toral generators. -/
def torusAlgHom : AddMonoidAlgebra K Y →ₐ[K] QuantizedEnvelopingAlgebra D q :=
  (ofWithoutSerre D q).comp (WithoutSerre.torusAlgHom D q)

/-- `e_y ↦ K_y`. -/
@[simp]
theorem torusAlgHom_single (y : Y) (c : K) :
    torusAlgHom D q (AddMonoidAlgebra.single y c) = c • k D q y := by
  simp [torusAlgHom]

/-- The torus map of `U` is the image of the torus map of the algebra without Serre relations. -/
@[simp]
theorem ofWithoutSerre_torusAlgHom (a : AddMonoidAlgebra K Y) :
    ofWithoutSerre D q (WithoutSerre.torusAlgHom D q a) = torusAlgHom D q a := (rfl)

/-- If `q = 0` or the Serre quantum factorials are nonzero,
`K[Y] → QuantizedEnvelopingAlgebra D q` is injective: the toral generators span a copy of the
group algebra `K[Y]`. -/
theorem torusAlgHom_injective
    (hserre : q ≠ 0 → ∀ i j, i ≠ j →
      quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    Function.Injective (torusAlgHom D q) := by
  have h : ⇑(torusAlgHom D q) = Finsupp.linearCombination K (k D q) ∘ AddMonoidAlgebra.coeff := by
    ext x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, Function.comp_apply, AddMonoidAlgebra.coeff_add]
    | single y c => simp
  rw [h]
  exact Function.Injective.comp (linearIndependent_k D q hserre) AddMonoidAlgebra.coeff_injective

/-- For a datum without simple roots, `U` is the group algebra of the full torus: `K[Y] → U` is
bijective. -/
theorem torusAlgHom_bijective_of_isEmpty [IsEmpty ι] :
    Function.Bijective (torusAlgHom D q) := by
  refine ⟨torusAlgHom_injective D q fun _ i => isEmptyElim i, fun u => ?_⟩
  induction u using QuantizedEnvelopingAlgebra.induction with
  | algebraMap' c => exact ⟨algebraMap K _ c, AlgHom.commutes _ c⟩
  | e i => exact isEmptyElim i
  | f i => exact isEmptyElim i
  | k y => exact ⟨AddMonoidAlgebra.single y 1, by simp⟩
  | add a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', map_add _ _ _⟩
  | mul a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' * b', map_mul _ _ _⟩


/-! ### The full torus as a Hopf subalgebra -/

section Hopf

/-- The image of `K[Y] → U` is the subalgebra `U⁰` generated by the toral generators `K_y`. -/
theorem range_torusAlgHom : (torusAlgHom D q).range = Algebra.adjoin K (Set.range (k D q)) := by
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · rintro _ ⟨a, rfl⟩
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simpa using add_mem ha hb
    | single y c =>
      simpa using Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self y)) c
  · rintro _ ⟨y, rfl⟩
    exact (AlgHom.mem_range _).2 ⟨AddMonoidAlgebra.single y 1, by simp⟩

variable (hserre : ∀ i j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)

/-- `K[Y] → U`, `e_y ↦ K_y`, as a map of bialgebras: each `K_y` is group-like. -/
def torusBialgHom :
    letI := bialgebra D q hserre
    AddMonoidAlgebra K Y →ₐc[K] QuantizedEnvelopingAlgebra D q :=
  letI := bialgebra D q hserre
  BialgHom.ofAlgHom (torusAlgHom D q)
    (AddMonoidAlgebra.algHom_ext (fun y => by simp [bialgebra_counitAlgHom])
      (Subsingleton.elim _ _))
    (AddMonoidAlgebra.algHom_ext (fun y => by simp [bialgebra_comulAlgHom])
      (Subsingleton.elim _ _))

@[simp]
theorem torusBialgHom_apply (a : AddMonoidAlgebra K Y) :
    letI := bialgebra D q hserre
    torusBialgHom D q hserre a = torusAlgHom D q a := (rfl)

/-- The bialgebra map `K[Y] → U` is injective. -/
theorem torusBialgHom_injective :
    letI := bialgebra D q hserre
    Function.Injective (torusBialgHom D q hserre) :=
  torusAlgHom_injective D q fun _ => hserre

/-- `K[Y] → U` intertwines the antipodes: `S(K_y) = K_(-y)`. -/
theorem antipode_torusAlgHom (a : AddMonoidAlgebra K Y) :
    letI := hopfAlgebra D q hserre
    HopfAlgebra.antipode K (torusAlgHom D q a) = torusAlgHom D q (HopfAlgebra.antipode K a) := by
  let := hopfAlgebra D q hserre
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single y c => simp [AddMonoidAlgebra.antipode_single]

end Hopf

end QuantizedEnvelopingAlgebra

end TauCeti
