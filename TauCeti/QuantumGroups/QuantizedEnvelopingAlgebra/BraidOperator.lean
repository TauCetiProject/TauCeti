/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.Serre
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Presentation

import TauCeti.Algebra.DirectSum.Internal

/-!
# Lusztig's braid automorphisms

For a symmetrizable Cartan datum `D`, generic `q` and a node `i`, this file constructs Lusztig's
braid automorphism `Tᵢ` of `QuantizedEnvelopingAlgebra D q`: the algebra automorphism with the
generator values `braidImage`,

    Tᵢ(Eᵢ) = -FᵢKᵢ,   Tᵢ(Fᵢ) = -Kᵢ⁻¹Eᵢ,   Tᵢ(K_y) = K_(sᵢ y),
    Tᵢ(Eⱼ) = ∑_(r=0)^n (-1)^r qᵢ^(-r) Eᵢ^(n-r) Eⱼ Eᵢ^(r),
    Tᵢ(Fⱼ) = ∑_(r=0)^n (-1)^r qᵢ^r Fᵢ^(r) Fⱼ Fᵢ^(n-r)

for `j ≠ i` and `n = -aᵢⱼ`, with inverse

    Tᵢ⁻¹(Eᵢ) = -Kᵢ⁻¹Fᵢ,   Tᵢ⁻¹(Fᵢ) = -EᵢKᵢ,   Tᵢ⁻¹(K_y) = K_(sᵢ y),
    Tᵢ⁻¹(Eⱼ) = ∑_(r=0)^n (-1)^r qᵢ^(-r) Eᵢ^(r) Eⱼ Eᵢ^(n-r),
    Tᵢ⁻¹(Fⱼ) = ∑_(r=0)^n (-1)^r qᵢ^r Fᵢ^(n-r) Fⱼ Fᵢ^(r).

It maps each weight space `U_β` onto `U_(sᵢβ)`.

## Main definitions and results

* `braidOperator`: the automorphism `Tᵢ`; `exists_braidOperator`.
* `braidOperator_e_self`, `braidOperator_f_self`, `braidOperator_k`, `braidOperator_e_of_ne`,
  `braidOperator_f_of_ne`: the values on the generators.
* `braidOperator_symm_apply`: `Tᵢ⁻¹` is `Tᵢ` conjugated by the anti-involution `reverse`;
  `braidOperator_symm_e_self`, `braidOperator_symm_f_self`, `braidOperator_symm_k`,
  `braidOperator_symm_e_of_ne`, `braidOperator_symm_f_of_ne`: its values on the generators.
* `list_prod_map_reverse_braidOperator_symm_apply`: the inverse of a word in the `Tᵢ` is the
  reversed word conjugated by `reverse`.
* `map_braidOperator_gradedPiece`: `Tᵢ(U_β) = U_(sᵢβ)`, for the simple reflection
  `CartanDatum.rootLatticeReflection` of the root lattice.
* `coe_decompose_braidOperator`, `coe_decompose_braidOperator_symm`: the homogeneous components of
  `Tᵢ x` and `Tᵢ⁻¹ x`.
* `list_prod_map_braidOperator_mem_gradedPiece`: a word in the `Tᵢ` maps `U_β` into the weight space
  of the reflected degree.

## Implementation notes

`U` is defined by Lusztig's radical, so a map out of `U` must kill the radical. The quantum Serre
relations among the braid images hold when all quantum factorials `[n]_(qₖ)!` are nonzero
(`serreSum_braidImage_e_eq_zero_of_quantumFactorial_ne_zero`), and `GeneratorTuple.ofSerre` turns a
generator tuple satisfying them into one for `U`, since the Serre relations generate the radical for
generic `qᵢ`. Nonzero quantum factorials and generic `qᵢ` are the same condition
(`forall_quantumFactorial_ne_zero_iff`). The inverse is `σ ∘ Tᵢ ∘ σ` for the anti-involution `σ`
fixing the `Eⱼ` and `Fⱼ` and sending `K_y` to `K_(-y)`. One checks `Tᵢ ∘ σTᵢσ = id` on generators,
using the strings of `TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.Inverse`, and
the other composite is its conjugate by `σ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 37.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapter 8.
-/

public section

open DirectSum Finset MulOpposite

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))

local notation "U" => QuantizedEnvelopingAlgebra D q

/-- The generator values of `Tᵢ` satisfy all defining relations of `U` for generic `q`. -/
private noncomputable def braidGeneratorTuple (i : ι) : GeneratorTuple D q U :=
  .ofSerre hgen (braidTuple D q i fun _ => quantumFactorial_ne_zero (hgen i) _)
    (fun _ _ hjl => (serreSum_congr D q (by simp) (by simp)).trans
      (serreSum_braidImage_e_eq_zero_of_quantumFactorial_ne_zero
        (fun k n => quantumFactorial_ne_zero (hgen k) n) i hjl))
    (fun _ _ hjl => (serreSum_congr D q (by simp) (by simp)).trans
      (serreSum_braidImage_f_eq_zero_of_quantumFactorial_ne_zero
        (fun k n => quantumFactorial_ne_zero (hgen k) n) i hjl))

/-- Lusztig's braid operator `Tᵢ` as an algebra endomorphism of `U`. -/
private noncomputable def braidHom (i : ι) : U →ₐ[K] U := lift (braidGeneratorTuple hgen i)

private theorem braidHom_generator (i : ι) (g : Generator ι Y) :
    braidHom hgen i (generator D q g) = braidImage D q i g := by
  rw [braidHom, lift_generator, braidGeneratorTuple, GeneratorTuple.ofSerre_toGeneratorTuple]
  rcases g with j | j | y <;> simp

private theorem braidHom_e (i j : ι) : braidHom hgen i (e D q j) = braidImage D q i (.e j) :=
  by rw [← generator_e]; exact braidHom_generator hgen i (.e j)

private theorem braidHom_f (i j : ι) : braidHom hgen i (f D q j) = braidImage D q i (.f j) :=
  by rw [← generator_f]; exact braidHom_generator hgen i (.f j)

private theorem braidHom_k (i : ι) (y : Y) :
    braidHom hgen i (k D q y) = k D q (D.coreflection i y) := by
  simpa using braidHom_generator hgen i (.k y)

/-- The candidate inverse `x ↦ σ(Tᵢ(σ(x)))`, conjugating `Tᵢ` by the anti-involution `σ` fixing
the `Eⱼ`, `Fⱼ` and inverting the torus (`reverse`). -/
private noncomputable def braidHomInv (i : ι) : U →ₐ[K] U :=
  ((reverseOpEquiv D q).symm : Uᵐᵒᵖ →ₐ[K] U).comp
    ((AlgHom.op (braidHom hgen i)).comp (reverseOpEquiv D q : U →ₐ[K] Uᵐᵒᵖ))

private theorem braidHomInv_apply (i : ι) (x : U) :
    braidHomInv hgen i x = reverse D q (braidHom hgen i (reverse D q x)) := by
  simp [braidHomInv, reverse_apply]

omit [DecidableEq ι] in
/-- `aᵢⱼ + n - 1 = -1` for `n = -aᵢⱼ` and `i ≠ j`: the exponent in the reversed strings. -/
private theorem cartan_add_toNat_neg_cartan_sub_one {i j : ι} (hij : i ≠ j) :
    D.cartan i j + ((-D.cartan i j).toNat : ℤ) - 1 = -1 := by
  rw [D.natCast_toNat_neg_cartan hij]; ring

/-- `σTᵢσ(Eⱼ)`, for `j ≠ i`, is the raising string read backwards. -/
private theorem braidHomInv_e_eq_unop {i j : ι} (hij : i ≠ j) :
    braidHomInv hgen i (e D q j) = unop (qCommString (q ^ D.symmetrizer i) (D.cartan i j)
      (op (e D q i)) (op (e D q j)) (-D.cartan i j).toNat) := by
  simp [braidHomInv_apply, reverse_apply, braidHom_e, braidImage_e_of_ne D q hij, adStringE_def]

/-- `σTᵢσ(Fⱼ)`, for `j ≠ i`, is `(-qᵢ)ⁿ` times the lowering string read backwards. -/
private theorem braidHomInv_f_eq_unop {i j : ι} (hij : i ≠ j) :
    braidHomInv hgen i (f D q j) = (-q ^ D.symmetrizer i) ^ (-D.cartan i j).toNat •
      unop (qCommString (q ^ D.symmetrizer i) (D.cartan i j) (op (f D q i)) (op (f D q j))
        (-D.cartan i j).toNat) := by
  simp [braidHomInv_apply, reverse_apply, braidHom_f, braidImage_f_of_ne D q hij, adStringF_def]

private theorem braidHomInv_e_of_ne {i j : ι} (hij : i ≠ j) :
    braidHomInv hgen i (e D q j) =
      ((-1 : K) ^ (-D.cartan i j).toNat * (q ^ D.symmetrizer i) ^ (-((-D.cartan i j).toNat : ℤ)))
        • qCommString (q ^ D.symmetrizer i)⁻¹ (D.cartan i j) (e D q i) (e D q j)
          (-D.cartan i j).toNat := by
  rw [braidHomInv_e_eq_unop hgen hij, unop_qCommString_op_eq_smul (hgen i).ne_zero,
    cartan_add_toNat_neg_cartan_sub_one hij, mul_neg_one]

private theorem braidHomInv_f_of_ne {i j : ι} (hij : i ≠ j) :
    braidHomInv hgen i (f D q j) =
      qCommString (q ^ D.symmetrizer i)⁻¹ (D.cartan i j) (f D q i) (f D q j)
        (-D.cartan i j).toNat := by
  have hc := neg_one_pow_mul_zpow_neg_mul_neg_pow (hgen i).ne_zero (-D.cartan i j).toNat
  rw [braidHomInv_f_eq_unop hgen hij, unop_qCommString_op_eq_smul (hgen i).ne_zero,
    cartan_add_toNat_neg_cartan_sub_one hij, mul_neg_one, smul_smul, mul_comm, hc, one_smul]

private theorem braidHom_braidHomInv_generator (i : ι) (g : Generator ι Y) :
    braidHom hgen i (braidHomInv hgen i (generator D q g)) = generator D q g := by
  rcases g with j | j | y
  · rcases eq_or_ne i j with rfl | hij
    · simp [braidHomInv_apply, braidHom_e, braidHom_f, braidHom_k, simpleK_def, simpleKInv_def]
    · rw [generator_e, braidHomInv_e_of_ne hgen hij, map_smul, map_qCommString, braidHom_e,
        braidHom_e, qCommString_braidImage_e hij (quantumFactorial_ne_zero (hgen i) _), smul_smul,
        neg_one_pow_mul_zpow_neg_mul_neg_pow (hgen i).ne_zero, one_smul]
  · rcases eq_or_ne i j with rfl | hij
    · simp [braidHomInv_apply, braidHom_e, braidHom_f, braidHom_k, simpleK_def, simpleKInv_def,
        mul_assoc]
    · rw [generator_f, braidHomInv_f_of_ne hgen hij, map_qCommString, braidHom_f, braidHom_f,
        qCommString_braidImage_f hij (quantumFactorial_ne_zero (hgen i) _)]
  · simp [braidHomInv_apply, braidHom_k]

private theorem braidHom_comp_braidHomInv (i : ι) :
    (braidHom hgen i).comp (braidHomInv hgen i) = AlgHom.id K U := by
  ext j
  · simpa only [generator_e, AlgHom.comp_apply, AlgHom.id_apply] using
      braidHom_braidHomInv_generator hgen i (.e j)
  · simpa only [generator_f, AlgHom.comp_apply, AlgHom.id_apply] using
      braidHom_braidHomInv_generator hgen i (.f j)
  · simpa only [generator_k, AlgHom.comp_apply, AlgHom.id_apply] using
      braidHom_braidHomInv_generator hgen i (.k j)

private theorem braidHomInv_comp_braidHom (i : ι) :
    (braidHomInv hgen i).comp (braidHom hgen i) = AlgHom.id K U := by
  refine AlgHom.ext fun x => ?_
  have h := AlgHom.congr_fun (braidHom_comp_braidHomInv hgen i) (reverse D q x)
  simp only [AlgHom.comp_apply, braidHomInv_apply, reverse_reverse, AlgHom.id_apply] at h ⊢
  rw [h, reverse_reverse]

/-- **Lusztig's braid automorphism** `Tᵢ = T''ᵢ,₁` of `U` for generic `q`: the algebra automorphism
with `Tᵢ(Eᵢ) = -FᵢKᵢ`, `Tᵢ(Fᵢ) = -Kᵢ⁻¹Eᵢ`, `Tᵢ(K_y) = K_(sᵢy)`, and for `j ≠ i` with
`n = -aᵢⱼ`, `Tᵢ(Eⱼ) = ∑_(r ≤ n) (-1)^r qᵢ^(-r) Eᵢ^(n-r) Eⱼ Eᵢ^(r)` and
`Tᵢ(Fⱼ) = ∑_(r ≤ n) (-1)^r qᵢ^r Fᵢ^(r) Fⱼ Fᵢ^(n-r)` (`braidImage`). -/
noncomputable def braidOperator (i : ι) : U ≃ₐ[K] U :=
  AlgEquiv.ofAlgHom (braidHom hgen i) (braidHomInv hgen i) (braidHom_comp_braidHomInv hgen i)
    (braidHomInv_comp_braidHom hgen i)

/-- `braidOperator` applies the `braidHom` it was built from. -/
private theorem braidOperator_apply (i : ι) (x : U) : braidOperator hgen i x = braidHom hgen i x :=
  rfl

@[simp] theorem braidOperator_generator (i : ι) (g : Generator ι Y) :
    braidOperator hgen i (generator D q g) = braidImage D q i g := by
  rw [braidOperator_apply, braidHom_generator]

theorem braidOperator_e (i j : ι) : braidOperator hgen i (e D q j) = braidImage D q i (.e j) := by
  rw [braidOperator_apply, braidHom_e]

theorem braidOperator_f (i j : ι) : braidOperator hgen i (f D q j) = braidImage D q i (.f j) := by
  rw [braidOperator_apply, braidHom_f]

@[simp] theorem braidOperator_e_self (i : ι) :
    braidOperator hgen i (e D q i) = -(f D q i * simpleK D q i) := by
  rw [braidOperator_e, braidImage_e_self]

@[simp] theorem braidOperator_f_self (i : ι) :
    braidOperator hgen i (f D q i) = -(simpleKInv D q i * e D q i) := by
  rw [braidOperator_f, braidImage_f_self]

/-- `Tᵢ(K_y) = K_(sᵢy)`. -/
@[simp] theorem braidOperator_k (i : ι) (y : Y) :
    braidOperator hgen i (k D q y) = k D q (D.coreflection i y) := by
  rw [braidOperator_apply, braidHom_k]

/-- `Tᵢ(Kⱼ) = Kⱼ Kᵢ^(-aᵢⱼ)`, written additively in the torus. -/
theorem braidOperator_simpleK (i j : ι) :
    braidOperator hgen i (simpleK D q j) =
      k D q (D.simpleTorus j - D.cartan i j • D.simpleTorus i) := by
  rw [simpleK_def, braidOperator_k, D.coreflection_simpleTorus]

theorem braidOperator_e_of_ne {i j : ι} (hij : i ≠ j) :
    braidOperator hgen i (e D q j) = adStringE D q i j (-D.cartan i j).toNat := by
  rw [braidOperator_e, braidImage_e_of_ne D q hij]

theorem braidOperator_f_of_ne {i j : ι} (hij : i ≠ j) :
    braidOperator hgen i (f D q j) =
      (-q ^ D.symmetrizer i) ^ (-D.cartan i j).toNat • adStringF D q i j (-D.cartan i j).toNat := by
  rw [braidOperator_f, braidImage_f_of_ne D q hij]

/-- The inverse of `braidOperator` is the `braidHomInv` it was built from. -/
private theorem braidOperator_symm_eq (i : ι) (x : U) :
    (braidOperator hgen i).symm x = braidHomInv hgen i x :=
  rfl

/-- `Tᵢ⁻¹ = σ ∘ Tᵢ ∘ σ`, where `σ = reverse D q` is the anti-involution fixing the `Eⱼ`, `Fⱼ`. -/
theorem braidOperator_symm_apply (i : ι) (x : U) :
    (braidOperator hgen i).symm x = reverse D q (braidOperator hgen i (reverse D q x)) := by
  rw [braidOperator_symm_eq, braidHomInv_apply, braidOperator_apply]

@[simp] theorem braidOperator_symm_e_self (i : ι) :
    (braidOperator hgen i).symm (e D q i) = -(simpleKInv D q i * f D q i) := by
  simp [braidOperator_symm_apply, simpleK_def, simpleKInv_def]

@[simp] theorem braidOperator_symm_f_self (i : ι) :
    (braidOperator hgen i).symm (f D q i) = -(e D q i * simpleK D q i) := by
  simp [braidOperator_symm_apply, simpleK_def, simpleKInv_def]

@[simp] theorem braidOperator_symm_k (i : ι) (y : Y) :
    (braidOperator hgen i).symm (k D q y) = k D q (D.coreflection i y) := by
  simp [braidOperator_symm_apply]

/-- `Tᵢ⁻¹(Kᵢ) = Kᵢ⁻¹`. -/
@[simp] theorem braidOperator_symm_simpleK_self (i : ι) :
    (braidOperator hgen i).symm (simpleK D q i) = simpleKInv D q i := by
  rw [simpleK_def, braidOperator_symm_k, simpleKInv_def, D.coreflection_simpleTorus_self]

/-- `Tᵢ⁻¹(Kᵢ⁻¹) = Kᵢ`. -/
@[simp] theorem braidOperator_symm_simpleKInv_self (i : ι) :
    (braidOperator hgen i).symm (simpleKInv D q i) = simpleK D q i := by
  rw [simpleKInv_def, braidOperator_symm_k, simpleK_def, map_neg, D.coreflection_simpleTorus_self,
    neg_neg]

/-- `Tᵢ⁻¹(Eⱼ) = ∑_(r ≤ n) (-1)^r qᵢ^(-r) Eᵢ^(r) Eⱼ Eᵢ^(n-r)` for `j ≠ i`, `n = -aᵢⱼ`. -/
theorem braidOperator_symm_e_of_ne {i j : ι} (hij : i ≠ j) :
    (braidOperator hgen i).symm (e D q j) = ∑ r ∈ range ((-D.cartan i j).toNat + 1),
      ((-1 : K) ^ r * (q ^ D.symmetrizer i) ^ (-(r : ℤ))) •
        (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) r * e D q j *
          quantumDividedPower (q ^ D.symmetrizer i) (e D q i) ((-D.cartan i j).toNat - r)) := by
  rw [braidOperator_symm_eq, braidHomInv_e_eq_unop hgen hij, unop_qCommString_op,
    cartan_add_toNat_neg_cartan_sub_one hij]
  simp only [mul_neg_one]

/-- `Tᵢ⁻¹(Fⱼ) = ∑_(r ≤ n) (-1)^r qᵢ^r Fᵢ^(n-r) Fⱼ Fᵢ^(r)` for `j ≠ i`, `n = -aᵢⱼ`. -/
theorem braidOperator_symm_f_of_ne {i j : ι} (hij : i ≠ j) :
    (braidOperator hgen i).symm (f D q j) = ∑ r ∈ range ((-D.cartan i j).toNat + 1),
      ((-1 : K) ^ r * (q ^ D.symmetrizer i) ^ r) •
        (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) ((-D.cartan i j).toNat - r) *
          f D q j * quantumDividedPower (q ^ D.symmetrizer i) (f D q i) r) := by
  rw [braidOperator_symm_eq, braidHomInv_f_of_ne hgen hij, qCommString_def]
  refine sum_congr rfl fun r _ => ?_
  rw [quantumDividedPower_inv, quantumDividedPower_inv, inv_zpow',
    cartan_add_toNat_neg_cartan_sub_one hij, mul_neg_one, neg_neg, zpow_natCast]

/-- The inverse of a word in the braid operators is the reversed word, up to the anti-involution
`reverse`, which fixes the `Eₖ` and `Fₖ`. -/
theorem list_prod_map_reverse_braidOperator_symm_apply (w : List ι)
    (u : QuantizedEnvelopingAlgebra D q) :
    (w.reverse.map (braidOperator hgen)).prod.symm u =
      reverse D q ((w.map (braidOperator hgen)).prod (reverse D q u)) := by
  rw [AlgEquiv.symm_apply_eq]
  induction w generalizing u with
  | nil => simp
  | cons i w ih =>
    have h (x : QuantizedEnvelopingAlgebra D q) :
        braidOperator hgen i (reverse D q (braidOperator hgen i x)) = reverse D q x := by
      have h := braidOperator_symm_apply hgen i (reverse D q x)
      rw [reverse_reverse] at h
      rw [← h, AlgEquiv.apply_symm_apply]
    simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_nil, mul_one, List.prod_cons, AlgEquiv.mul_apply, h]
    exact ih u

/-- `Tᵢ` maps the weight space `U_β` into `U_(sᵢβ)`. -/
theorem braidOperator_mem_gradedPiece (i : ι) {c : ι →₀ ℤ} {x : U}
    (hx : x ∈ gradedPiece D q c) :
    braidOperator hgen i x ∈ gradedPiece D q (D.rootLatticeReflection i c) := by
  rw [gradedPiece_def] at hx
  refine TauCeti.GradedAlgebra.map_mem_of_mem_wordSpan (braidOperator hgen i)
    (D.rootLatticeReflection i).toLinearMap.toAddMonoidHom ?_ hx
  rintro (j | j | y) <;> rw [braidOperator_generator]
  · simpa using braidImage_e_mem_gradedPiece (D := D) (q := q) i j
  · simpa using braidImage_f_mem_gradedPiece (D := D) (q := q) i j
  · simpa using k_mem_gradedPiece (D := D) (q := q) _

/-- A word in the braid automorphisms maps `U_β` into the weight space of the reflected degree. -/
theorem list_prod_map_braidOperator_mem_gradedPiece (w : List ι) {c : ι →₀ ℤ} {x : U}
    (hx : x ∈ gradedPiece D q c) :
    (w.map (braidOperator hgen)).prod x ∈
      gradedPiece D q ((w.map D.rootLatticeReflection).prod c) := by
  induction w with
  | nil => simpa using hx
  | cons i w ih => exact braidOperator_mem_gradedPiece hgen i ih

/-- `Tᵢ⁻¹` maps the weight space `U_β` into `U_(sᵢβ)`. -/
theorem braidOperator_symm_mem_gradedPiece (i : ι) {c : ι →₀ ℤ} {x : U}
    (hx : x ∈ gradedPiece D q c) :
    (braidOperator hgen i).symm x ∈ gradedPiece D q (D.rootLatticeReflection i c) := by
  rw [braidOperator_symm_apply]
  exact reverse_mem_gradedPiece (braidOperator_mem_gradedPiece hgen i (reverse_mem_gradedPiece hx))

/-- `Tᵢ(U_β) = U_(sᵢβ)`. -/
theorem map_braidOperator_gradedPiece (i : ι) (c : ι →₀ ℤ) :
    (gradedPiece D q c).map (braidOperator hgen i : U →ₗ[K] U) =
      gradedPiece D q (D.rootLatticeReflection i c) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun x hx =>
    braidOperator_mem_gradedPiece hgen i hx) fun x hx => ?_
  have h := braidOperator_symm_mem_gradedPiece hgen i hx
  rw [D.rootLatticeReflection_rootLatticeReflection] at h
  exact ⟨_, h, (braidOperator hgen i).apply_symm_apply x⟩

/-- The degree-`c` component of `Tᵢ x` is the image under `Tᵢ` of the degree-`sᵢc` component of
`x`. -/
@[simp]
theorem coe_decompose_braidOperator (i : ι) (x : U) (c : ι →₀ ℤ) :
    (decompose (gradedPiece D q) (braidOperator hgen i x) c : U) =
      braidOperator hgen i (decompose (gradedPiece D q) x (D.rootLatticeReflection i c) : U) := by
  have h := map_decompose_shift (gradedPiece D q) (gradedPiece D q)
    (braidOperator hgen i : U →+ U) (D.rootLatticeReflection i)
    (D.rootLatticeReflection i).injective (fun _ _ hx => braidOperator_mem_gradedPiece hgen i hx)
    (D.rootLatticeReflection i c) x
  rw [D.rootLatticeReflection_rootLatticeReflection] at h
  exact h.symm

/-- The degree-`c` component of `Tᵢ⁻¹ x` is the image under `Tᵢ⁻¹` of the degree-`sᵢc` component of
`x`. -/
@[simp]
theorem coe_decompose_braidOperator_symm (i : ι) (x : U) (c : ι →₀ ℤ) :
    (decompose (gradedPiece D q) ((braidOperator hgen i).symm x) c : U) =
      (braidOperator hgen i).symm
        (decompose (gradedPiece D q) x (D.rootLatticeReflection i c) : U) := by
  have h := map_decompose_shift (gradedPiece D q) (gradedPiece D q)
    ((braidOperator hgen i).symm : U →+ U) (D.rootLatticeReflection i)
    (D.rootLatticeReflection i).injective
    (fun _ _ hx => braidOperator_symm_mem_gradedPiece hgen i hx) (D.rootLatticeReflection i c) x
  rw [D.rootLatticeReflection_rootLatticeReflection] at h
  exact h.symm

/-- **Braid automorphisms** (Lusztig, Chapter 37): when all quantum factorials `[n]_(qᵢ)!` are
nonzero (equivalently, every `qᵢ` is generic), for every `i` there is a `K`-algebra automorphism
`Tᵢ` of `U` with the generator values of `braidImage`. -/
theorem exists_braidOperator (hfac : ∀ i n, quantumFactorial (q ^ D.symmetrizer i) n ≠ 0)
    (i : ι) : ∃ T : U ≃ₐ[K] U, ∀ g, T (generator D q g) = braidImage D q i g :=
  ⟨braidOperator (fun i => forall_quantumFactorial_ne_zero_iff.mp (hfac i)) i,
    braidOperator_generator _ i⟩

end QuantizedEnvelopingAlgebra

end TauCeti
