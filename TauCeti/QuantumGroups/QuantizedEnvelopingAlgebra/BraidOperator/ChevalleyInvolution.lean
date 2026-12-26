/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator

/-!
# Lusztig's braid operators and the Chevalley involution

Let `ω` be the Chevalley involution of `U = QuantizedEnvelopingAlgebra D q`, which exchanges `Eₗ`
and `Fₗ` and inverts `K_y`. Lusztig's braid operator `Tᵢ` commutes with `ω` up to a scalar on every
graded piece: if `u` has degree `β` in the root lattice, then
`Tᵢ (ω u) = (-qᵢ)^(-⟨β, hᵢ⟩) ω (Tᵢ u)`.

So for a word `T` in the braid operators, `T Fₗ` is a nonzero multiple of `ω (T Eₗ)`. For example,
`T Fₗ` is in the negative half of `U` as soon as `T Eₗ` is in the positive half.

## Main results

* `braidOperator_chevalleyInvolution`, `braidOperator_symm_chevalleyInvolution`: the formula for
  `Tᵢ` and for `Tᵢ⁻¹`, with the same scalar.
* `exists_list_prod_map_braidOperator_chevalleyInvolution`: a word in the braid operators commutes
  with `ω` up to a nonzero scalar on every graded piece, the same scalar for all elements of the
  piece.
* `braidOperator_negativeHalf`: `Tᵢ` on the negative half of `U` is the Chevalley conjugate of `Tᵢ`
  on the positive half, up to a diagonal scaling of Lusztig's half algebra.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 37.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))
  {c : ι →₀ ℤ} {u : QuantizedEnvelopingAlgebra D q}

/-- `Tᵢ(Fₗ) = (-qᵢ)^(-aᵢₗ) ω(Tᵢ(Eₗ))`. -/
private theorem braidOperator_f_eq_zpow_smul (i l : ι) :
    braidOperator hgen i (f D q l) = (-q ^ D.symmetrizer i) ^ (-D.cartan i l) •
      chevalleyInvolution D q (braidOperator hgen i (e D q l)) := by
  rw [braidOperator_f, braidOperator_e, braidImage_f_eq_smul_chevalleyInvolution (hgen i).ne_zero]
  congr 1
  split_ifs with h
  · subst h
    rw [D.cartan_apply_self, Even.neg_zpow (by decide)]
  · rw [← zpow_natCast, D.natCast_toNat_neg_cartan (Ne.symm h)]

/-- The comparison of `Tᵢ` with the Chevalley involution on the generators. -/
private theorem braidOperator_chevalleyInvolution_generator (i : ι) (g : Generator ι Y) :
    braidOperator hgen i (chevalleyInvolution D q (generator D q g)) =
      (-q ^ D.symmetrizer i) ^ (-Finsupp.linearCombination ℤ (D.cartan i) (generatorDegree g)) •
        chevalleyInvolution D q (braidOperator hgen i (generator D q g)) := by
  rcases g with j | j | y
  · rw [generator_e, chevalleyInvolution_e, braidOperator_f_eq_zpow_smul]
    simp
  · rw [generator_f, chevalleyInvolution_f, braidOperator_f_eq_zpow_smul, map_smul,
      chevalleyInvolution_chevalleyInvolution, smul_smul,
      ← zpow_add₀ (neg_ne_zero.mpr (hgen i).ne_zero)]
    simp
  · rw [generator_k, chevalleyInvolution_k, braidOperator_k, braidOperator_k,
      chevalleyInvolution_k, map_neg]
    simp

/-- **`Tᵢ` and the Chevalley involution**: `Tᵢ (ω u) = (-qᵢ)^(-⟨β, hᵢ⟩) ω (Tᵢ u)` for `u` of degree
`β`. -/
theorem braidOperator_chevalleyInvolution (i : ι) (hu : u ∈ gradedPiece D q c) :
    braidOperator hgen i (chevalleyInvolution D q u) =
      (-q ^ D.symmetrizer i) ^ (-Finsupp.linearCombination ℤ (D.cartan i) c) •
        chevalleyInvolution D q (braidOperator hgen i u) := by
  let A := (chevalleyInvolution D q).trans (braidOperator hgen i)
  let B := (braidOperator hgen i).trans (chevalleyInvolution D q)
  let ψ : AddChar (ι →₀ ℤ) K :=
    { toFun := fun c ↦ (-q ^ D.symmetrizer i) ^ (-Finsupp.linearCombination ℤ (D.cartan i) c)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun c d ↦ by
        rw [map_add, neg_add, zpow_add₀ (neg_ne_zero.mpr (hgen i).ne_zero)] }
  rw [gradedPiece_def] at hu
  have h : B.symm (A u) = ψ c • u :=
    (A.trans B.symm).toAlgHom.apply_eq_smul_of_mem_wordSpan ψ (fun g ↦
      B.symm_apply_eq.2 <| (braidOperator_chevalleyInvolution_generator hgen i g).trans
        (map_smul B _ _).symm) hu
  exact (B.symm_apply_eq.1 h).trans (map_smul B _ _)

/-- `Tᵢ⁻¹ (ω u) = (-qᵢ)^(-⟨β, hᵢ⟩) ω (Tᵢ⁻¹ u)` for `u` of degree `β`. -/
theorem braidOperator_symm_chevalleyInvolution (i : ι) (hu : u ∈ gradedPiece D q c) :
    (braidOperator hgen i).symm (chevalleyInvolution D q u) =
      (-q ^ D.symmetrizer i) ^ (-Finsupp.linearCombination ℤ (D.cartan i) c) •
        chevalleyInvolution D q ((braidOperator hgen i).symm u) := by
  have ht : -q ^ D.symmetrizer i ≠ 0 := neg_ne_zero.mpr (hgen i).ne_zero
  have h := braidOperator_chevalleyInvolution hgen i (braidOperator_symm_mem_gradedPiece hgen i hu)
  rw [AlgEquiv.symm_apply_eq, map_smul, h, AlgEquiv.apply_symm_apply,
    D.linearCombination_cartan_rootLatticeReflection, smul_smul, ← zpow_add₀ ht]
  simp

/-- A word in the braid operators commutes with the Chevalley involution up to a nonzero scalar on
every graded piece. The scalar is the same for all elements of the piece. -/
theorem exists_list_prod_map_braidOperator_chevalleyInvolution (w : List ι)
    (c : ι →₀ ℤ) : ∃ a : K, a ≠ 0 ∧ ∀ u ∈ gradedPiece D q c,
      (w.map (braidOperator hgen)).prod (chevalleyInvolution D q u) =
        a • chevalleyInvolution D q ((w.map (braidOperator hgen)).prod u) := by
  induction w with
  | nil => exact ⟨1, one_ne_zero, fun u _ ↦ by simp⟩
  | cons i w ih =>
    obtain ⟨a, ha, h⟩ := ih
    refine ⟨a * (-q ^ D.symmetrizer i) ^ (-Finsupp.linearCombination ℤ (D.cartan i)
      ((w.map D.rootLatticeReflection).prod c)),
      mul_ne_zero ha (zpow_ne_zero _ (neg_ne_zero.mpr (hgen i).ne_zero)), fun u hu ↦ ?_⟩
    simp only [List.map_cons, List.prod_cons, AlgEquiv.mul_apply]
    rw [h u hu, map_smul, braidOperator_chevalleyInvolution hgen i
      (list_prod_map_braidOperator_mem_gradedPiece hgen w hu), smul_smul]

/-! ### The braid operator on the negative half -/

local notation "χ" => cartanBraiding D q
local notation "hχ" => cartanBraiding_symm D q
local notation "H" => Half χ hχ
local notation "U" => QuantizedEnvelopingAlgebra D q

/-- `Tᵢ` on the negative half is the Chevalley conjugate of `Tᵢ` on the positive half, up to the
diagonal scaling which multiplies `θᵢ` by `qᵢ⁻²` and `θₗ`, for `l ≠ i`, by `(-qᵢ)^(-aᵢₗ)`. -/
theorem braidOperator_negativeHalf (i : ι) (x : H) :
    braidOperator hgen i (negativeHalf D q x) =
      chevalleyInvolution D q (braidOperator hgen i (positiveHalf D q (halfScale χ hχ
        (fun l => if l = i then (q ^ D.symmetrizer i) ^ (-2 : ℤ) else
          (-q ^ D.symmetrizer i) ^ (-D.cartan i l).toNat) x))) := by
  have h : (braidOperator hgen i : U →ₐ[K] U).comp (negativeHalf D q) =
      (chevalleyInvolution D q : U →ₐ[K] U).comp ((braidOperator hgen i : U →ₐ[K] U).comp
        ((positiveHalf D q).comp (halfScale χ hχ fun l =>
          if l = i then (q ^ D.symmetrizer i) ^ (-2 : ℤ) else
            (-q ^ D.symmetrizer i) ^ (-D.cartan i l).toNat))) :=
    half_algHom_ext_generators χ hχ fun l => by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, negativeHalf_generator,
        halfScale_generator, map_smul, positiveHalf_generator, braidOperator_f, braidOperator_e]
      exact braidImage_f_eq_smul_chevalleyInvolution (hgen i).ne_zero l
  exact DFunLike.congr_fun h x

end TauCeti.QuantizedEnvelopingAlgebra
