/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.Serre
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Presentation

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

* `CartanDatum.rootLatticeReflection`: the simple reflection `sᵢ` of the root lattice `ι →₀ ℤ`.
* `braidGeneratorTuple`: the generator values as a generator tuple of `U`.
* `braidOperator`: the automorphism `Tᵢ`; `exists_braidOperator`.
* `braidOperator_e_self`, `braidOperator_f_self`, `braidOperator_k`, `braidOperator_e_of_ne`,
  `braidOperator_f_of_ne`: the values on the generators.
* `braidOperator_symm_apply`: `Tᵢ⁻¹` is `Tᵢ` conjugated by the anti-involution `reverseOpEquiv`;
  `braidOperator_symm_e_self`, `braidOperator_symm_f_self`, `braidOperator_symm_k`,
  `braidOperator_symm_e_of_ne`, `braidOperator_symm_f_of_ne`: its values on the generators.
* `map_braidOperator_gradedPiece`: `Tᵢ(U_β) = U_(sᵢβ)`.

## Implementation notes

The quantum Serre relations among the braid images hold when all quantum factorials `[n]_(qₖ)!`
are nonzero (`serreSum_braidImage_e_eq_zero_of_quantumFactorial_ne_zero`), and
`GeneratorTuple.ofSerre` turns a generator
tuple satisfying them into one for `U`; this is where genericity of every `qᵢ` enters. The inverse
is `σ ∘ Tᵢ ∘ σ` for the anti-involution `σ` fixing the `Eⱼ` and `Fⱼ` and sending `K_y` to
`K_(-y)`. One checks `Tᵢ ∘ σTᵢσ = id` on generators, using the strings of
`TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.Inverse`, and the other composite is
its conjugate by `σ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 37.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapter 8.
-/

public section

open Finset MulOpposite

namespace TauCeti

section Reverse

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Reading a `q`-commutator string backwards: the string of `op z` and `op w` in `Aᵐᵒᵖ` is the sum
`∑_{t ≤ r} (-1)^t q^(t(a + r - 1)) z^(t) w z^(r - t)` in `A`. -/
theorem unop_qCommString_op (q : K) (a : ℤ) (z w : A) (r : ℕ) :
    unop (qCommString q a (op z) (op w) r) = ∑ t ∈ range (r + 1),
      ((-1 : K) ^ t * q ^ ((t : ℤ) * (a + r - 1))) •
        (quantumDividedPower q z t * w * quantumDividedPower q z (r - t)) := by
  simp [qCommString_def, ← op_quantumDividedPower, mul_assoc]

/-- Reading a `q`-commutator string backwards gives, up to the factor `(-1)^r q^(r(a + r - 1))`,
the string in the parameter `q⁻¹`. -/
theorem unop_qCommString_op_eq_smul {q : K} (hq : q ≠ 0) (a : ℤ) (z w : A) (r : ℕ) :
    unop (qCommString q a (op z) (op w) r) =
      ((-1 : K) ^ r * q ^ ((r : ℤ) * (a + r - 1))) • qCommString q⁻¹ a z w r := by
  rw [unop_qCommString_op, qCommString_def, smul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun t ht => ?_
  have ht : t ≤ r := Nat.lt_succ_iff.mp (mem_range.mp ht)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self ht, quantumDividedPower_inv, quantumDividedPower_inv,
    smul_smul]
  congr 1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_sub_cancel_left, inv_zpow', pow_add]
  have h1 : (-1 : K) ^ t * (-1) ^ t = 1 := by rw [← mul_pow]; norm_num
  have h2 : q ^ (((t + d : ℕ) : ℤ) * (a + (t + d : ℕ) - 1)) *
      q ^ (-((t : ℤ) * (a + (t + d : ℕ) - 1))) =
      q ^ ((d : ℤ) * (a + (t + d : ℕ) - 1)) := by
    rw [← zpow_add₀ hq]; congr 1; push_cast; ring
  linear_combination -((-1 : K) ^ d * q ^ ((d : ℤ) * (a + (t + d : ℕ) - 1))) * h1 -
    (-1 : K) ^ t * (-1) ^ t * (-1) ^ d * h2

end Reverse

namespace CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- The simple reflection `sᵢ` of the root lattice `ι →₀ ℤ`: `sᵢ c = c - ⟨c, hᵢ⟩ εᵢ`, where
`⟨εⱼ, hᵢ⟩ = aᵢⱼ` and `εᵢ = Finsupp.single i 1`. -/
noncomputable def rootLatticeReflection (i : ι) : (ι →₀ ℤ) ≃ₗ[ℤ] (ι →₀ ℤ) :=
  Module.reflection (f := Finsupp.linearCombination ℤ (D.cartan i)) (x := Finsupp.single i 1)
    (by simp)

theorem rootLatticeReflection_apply (i : ι) (c : ι →₀ ℤ) :
    D.rootLatticeReflection i c =
      c - Finsupp.linearCombination ℤ (D.cartan i) c • Finsupp.single i 1 :=
  Module.reflection_apply c _

@[simp] theorem rootLatticeReflection_single (i j : ι) :
    D.rootLatticeReflection i (Finsupp.single j 1) =
      Finsupp.single j 1 - D.cartan i j • Finsupp.single i 1 := by
  simp [rootLatticeReflection_apply]

@[simp] theorem rootLatticeReflection_rootLatticeReflection (i : ι) (c : ι →₀ ℤ) :
    D.rootLatticeReflection i (D.rootLatticeReflection i c) = c :=
  Module.involutive_reflection _ c

end CartanDatum

namespace QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))

local notation "U" => QuantizedEnvelopingAlgebra D q

/-- The generator values of `Tᵢ` satisfy all defining relations of `U` for generic `q`. -/
noncomputable def braidGeneratorTuple (i : ι) : GeneratorTuple D q U :=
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
the `Eⱼ`, `Fⱼ` and inverting the torus (`reverseOpEquiv`). -/
private noncomputable def braidHomInv (i : ι) : U →ₐ[K] U :=
  ((reverseOpEquiv D q).symm : Uᵐᵒᵖ →ₐ[K] U).comp
    ((AlgHom.op (braidHom hgen i)).comp (reverseOpEquiv D q : U →ₐ[K] Uᵐᵒᵖ))

private theorem braidHomInv_apply (i : ι) (x : U) :
    braidHomInv hgen i x = unop (reverseOpEquiv D q (braidHom hgen i
      (unop (reverseOpEquiv D q x)))) := by
  simp [braidHomInv]

private theorem braidHomInv_e_of_ne {i j : ι} (hij : i ≠ j) :
    braidHomInv hgen i (e D q j) =
      ((-1 : K) ^ (-D.cartan i j).toNat * (q ^ D.symmetrizer i) ^ (-((-D.cartan i j).toNat : ℤ)))
        • qCommString (q ^ D.symmetrizer i)⁻¹ (D.cartan i j) (e D q i) (e D q j)
          (-D.cartan i j).toNat := by
  rw [braidHomInv_apply, reverseOpEquiv_e, unop_op, braidHom_e, braidImage_e_of_ne D q hij,
    adStringE_def, map_qCommString, reverseOpEquiv_e, reverseOpEquiv_e,
    unop_qCommString_op_eq_smul ((isGenericQuantumParameter_iff.mp (hgen i)).1)]
  congr 3
  rw [D.natCast_toNat_neg_cartan hij]; ring

private theorem braidHomInv_f_of_ne {i j : ι} (hij : i ≠ j) :
    braidHomInv hgen i (f D q j) =
      qCommString (q ^ D.symmetrizer i)⁻¹ (D.cartan i j) (f D q i) (f D q j)
        (-D.cartan i j).toNat := by
  have hq := (isGenericQuantumParameter_iff.mp (hgen i)).1
  rw [braidHomInv_apply, reverseOpEquiv_f, unop_op, braidHom_f, braidImage_f_of_ne D q hij,
    adStringF_def, map_smul, map_qCommString, reverseOpEquiv_f, reverseOpEquiv_f, unop_smul,
    unop_qCommString_op_eq_smul hq, smul_smul]
  convert one_smul K _ using 2
  have hn := D.natCast_toNat_neg_cartan hij
  set n := (-D.cartan i j).toNat
  rw [show (n : ℤ) * (D.cartan i j + n - 1) = -n by rw [hn]; ring, zpow_neg, zpow_natCast,
    neg_pow, mul_assoc, ← mul_assoc ((q ^ D.symmetrizer i) ^ n), mul_comm _ ((-1 : K) ^ n),
    mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq), mul_one, ← mul_pow]
  norm_num

private theorem braidHom_braidHomInv_generator (i : ι) (g : Generator ι Y) :
    braidHom hgen i (braidHomInv hgen i (generator D q g)) = generator D q g := by
  have hq := (isGenericQuantumParameter_iff.mp (hgen i)).1
  rcases g with j | j | y
  · rcases eq_or_ne i j with rfl | hij
    · simp [braidHomInv_apply, braidHom_e, braidHom_f, braidHom_k, simpleK_def, simpleKInv_def]
    · rw [generator_e, braidHomInv_e_of_ne hgen hij, map_smul, map_qCommString, braidHom_e,
        braidHom_e, qCommString_braidImage_e hij (quantumFactorial_ne_zero (hgen i) _), smul_smul]
      convert one_smul K _ using 2
      rw [zpow_neg, zpow_natCast, neg_pow (q ^ D.symmetrizer i)]
      have h1 : (-1 : K) ^ (-D.cartan i j).toNat * (-1) ^ (-D.cartan i j).toNat = 1 := by
        rw [← mul_pow]; norm_num
      field_simp
      linear_combination h1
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
  have h := AlgHom.congr_fun (braidHom_comp_braidHomInv hgen i) (unop (reverseOpEquiv D q x))
  simp only [AlgHom.comp_apply, braidHomInv_apply, reverseOpEquiv_unop_reverseOpEquiv, unop_op,
    AlgHom.id_apply] at h ⊢
  rw [h, reverseOpEquiv_unop_reverseOpEquiv, unop_op]

/-- **Lusztig's braid automorphism** `Tᵢ = T''ᵢ,₁` of `U` for generic `q`: the algebra automorphism
with `Tᵢ(Eᵢ) = -FᵢKᵢ`, `Tᵢ(Fᵢ) = -Kᵢ⁻¹Eᵢ`, `Tᵢ(K_y) = K_(sᵢy)`, and for `j ≠ i` with
`n = -aᵢⱼ`, `Tᵢ(Eⱼ) = ∑_(r ≤ n) (-1)^r qᵢ^(-r) Eᵢ^(n-r) Eⱼ Eᵢ^(r)` and
`Tᵢ(Fⱼ) = ∑_(r ≤ n) (-1)^r qᵢ^r Fᵢ^(r) Fⱼ Fᵢ^(n-r)` (`braidImage`). -/
noncomputable def braidOperator (i : ι) : U ≃ₐ[K] U :=
  AlgEquiv.ofAlgHom (braidHom hgen i) (braidHomInv hgen i) (braidHom_comp_braidHomInv hgen i)
    (braidHomInv_comp_braidHom hgen i)

@[simp] theorem braidOperator_generator (i : ι) (g : Generator ι Y) :
    braidOperator hgen i (generator D q g) = braidImage D q i g :=
  braidHom_generator hgen i g

theorem braidOperator_e (i j : ι) : braidOperator hgen i (e D q j) = braidImage D q i (.e j) :=
  braidHom_e hgen i j

theorem braidOperator_f (i j : ι) : braidOperator hgen i (f D q j) = braidImage D q i (.f j) :=
  braidHom_f hgen i j

@[simp] theorem braidOperator_e_self (i : ι) :
    braidOperator hgen i (e D q i) = -(f D q i * simpleK D q i) := by
  rw [braidOperator_e, braidImage_e_self]

@[simp] theorem braidOperator_f_self (i : ι) :
    braidOperator hgen i (f D q i) = -(simpleKInv D q i * e D q i) := by
  rw [braidOperator_f, braidImage_f_self]

/-- `Tᵢ(K_y) = K_(sᵢy)`. -/
@[simp] theorem braidOperator_k (i : ι) (y : Y) :
    braidOperator hgen i (k D q y) = k D q (D.coreflection i y) :=
  braidHom_k hgen i y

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

/-- `Tᵢ⁻¹ = σ ∘ Tᵢ ∘ σ`, where `σ` is the anti-involution of `reverseOpEquiv`. -/
theorem braidOperator_symm_apply (i : ι) (x : U) :
    (braidOperator hgen i).symm x =
      unop (reverseOpEquiv D q (braidOperator hgen i (unop (reverseOpEquiv D q x)))) :=
  braidHomInv_apply hgen i x

@[simp] theorem braidOperator_symm_e_self (i : ι) :
    (braidOperator hgen i).symm (e D q i) = -(simpleKInv D q i * f D q i) := by
  simp [braidOperator_symm_apply, simpleK_def, simpleKInv_def]

@[simp] theorem braidOperator_symm_f_self (i : ι) :
    (braidOperator hgen i).symm (f D q i) = -(e D q i * simpleK D q i) := by
  simp [braidOperator_symm_apply, simpleK_def, simpleKInv_def]

@[simp] theorem braidOperator_symm_k (i : ι) (y : Y) :
    (braidOperator hgen i).symm (k D q y) = k D q (D.coreflection i y) := by
  simp [braidOperator_symm_apply]

/-- `Tᵢ⁻¹(Eⱼ) = ∑_(r ≤ n) (-1)^r qᵢ^(-r) Eᵢ^(r) Eⱼ Eᵢ^(n-r)` for `j ≠ i`, `n = -aᵢⱼ`. -/
theorem braidOperator_symm_e_of_ne {i j : ι} (hij : i ≠ j) :
    (braidOperator hgen i).symm (e D q j) = ∑ r ∈ range ((-D.cartan i j).toNat + 1),
      ((-1 : K) ^ r * (q ^ D.symmetrizer i) ^ (-(r : ℤ))) •
        (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) r * e D q j *
          quantumDividedPower (q ^ D.symmetrizer i) (e D q i) ((-D.cartan i j).toNat - r)) := by
  rw [braidOperator_symm_apply, reverseOpEquiv_e, unop_op, braidOperator_e,
    braidImage_e_of_ne D q hij, adStringE_def, map_qCommString, reverseOpEquiv_e,
    reverseOpEquiv_e, unop_qCommString_op]
  refine sum_congr rfl fun r _ => ?_
  rw [D.natCast_toNat_neg_cartan hij]; congr 3; ring

/-- `Tᵢ⁻¹(Fⱼ) = ∑_(r ≤ n) (-1)^r qᵢ^r Fᵢ^(n-r) Fⱼ Fᵢ^(r)` for `j ≠ i`, `n = -aᵢⱼ`. -/
theorem braidOperator_symm_f_of_ne {i j : ι} (hij : i ≠ j) :
    (braidOperator hgen i).symm (f D q j) = ∑ r ∈ range ((-D.cartan i j).toNat + 1),
      ((-1 : K) ^ r * (q ^ D.symmetrizer i) ^ r) •
        (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) ((-D.cartan i j).toNat - r) *
          f D q j * quantumDividedPower (q ^ D.symmetrizer i) (f D q i) r) := by
  change braidHomInv hgen i (f D q j) = _
  rw [braidHomInv_f_of_ne hgen hij, qCommString_def]
  refine sum_congr rfl fun r _ => ?_
  rw [quantumDividedPower_inv, quantumDividedPower_inv, D.natCast_toNat_neg_cartan hij, inv_zpow',
    show -((r : ℤ) * (D.cartan i j + -D.cartan i j - 1)) = r by ring, zpow_natCast]

private theorem unop_reverseOpEquiv_mem_gradedPiece {c : ι →₀ ℤ} {x : U}
    (hx : x ∈ gradedPiece D q c) : unop (reverseOpEquiv D q x) ∈ gradedPiece D q c := by
  induction hx using gradedPiece_induction with
  | word l hl =>
    subst hl
    induction l with
    | nil => simpa using SetLike.GradedOne.one_mem (A := gradedPiece D q)
    | cons g l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, unop_mul]
      rw [add_comm]
      refine SetLike.mul_mem_graded ih ?_
      rcases g with j | j | y
      · simpa using e_mem_gradedPiece j
      · simpa using f_mem_gradedPiece j
      · simpa using k_mem_gradedPiece (D := D) (q := q) (-y)
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul a x _ hx => simpa using Submodule.smul_mem _ a hx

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

/-- `Tᵢ⁻¹` maps the weight space `U_β` into `U_(sᵢβ)`. -/
theorem braidOperator_symm_mem_gradedPiece (i : ι) {c : ι →₀ ℤ} {x : U}
    (hx : x ∈ gradedPiece D q c) :
    (braidOperator hgen i).symm x ∈ gradedPiece D q (D.rootLatticeReflection i c) := by
  rw [braidOperator_symm_apply]
  exact unop_reverseOpEquiv_mem_gradedPiece
    (braidOperator_mem_gradedPiece hgen i (unop_reverseOpEquiv_mem_gradedPiece hx))

/-- `Tᵢ(U_β) = U_(sᵢβ)`. -/
theorem map_braidOperator_gradedPiece (i : ι) (c : ι →₀ ℤ) :
    (gradedPiece D q c).map (braidOperator hgen i : U →ₗ[K] U) =
      gradedPiece D q (D.rootLatticeReflection i c) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun x hx =>
    braidOperator_mem_gradedPiece hgen i hx) fun x hx => ?_
  have h := braidOperator_symm_mem_gradedPiece hgen i hx
  rw [D.rootLatticeReflection_rootLatticeReflection] at h
  exact ⟨_, h, (braidOperator hgen i).apply_symm_apply x⟩

include hgen in
/-- **Braid automorphisms** (Lusztig, Chapter 37): for generic `q` and every `i` there is a
`K`-algebra automorphism `Tᵢ` of `U` with the generator values of `braidImage`. -/
theorem exists_braidOperator (i : ι) :
    ∃ T : U ≃ₐ[K] U, ∀ g, T (generator D q g) = braidImage D q i g :=
  ⟨braidOperator hgen i, braidOperator_generator hgen i⟩

end QuantizedEnvelopingAlgebra

end TauCeti
