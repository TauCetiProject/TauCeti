/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.GreenTau.Basic
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Galois.Basic
import TauCeti.Algebra.Polynomial.Irreducible
import TauCeti.FieldTheory.Finite.CharpolyMulLeft
import TauCeti.FieldTheory.Finite.Galois.Units
import TauCeti.GroupTheory.GroupAction.SubsetProduct
import TauCeti.NumberTheory.MulChar.Injective
import TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal.Indecomposable
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Frobenius
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.HarishChandra
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Irreducible
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.VirtualCharacter
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The irreducible cuspidal characters of `GL_n(𝔽_q)`

Let `k` be a finite field with `q` elements, `K` an algebraically closed extension of `k` and
`T : MulChar K ℂ` a character injective on the `(q ^ n - 1)`-th roots of unity. Green's cuspidal
functions `τ_P = TauCeti.HallAlgebra.greenTau T P`, for `P` monic irreducible of degree `n ≥ 1` with
`P ≠ X`, restrict to irreducible cuspidal characters of `GL_n(k)`
(`TauCeti.HallAlgebra.toClassFunction_greenTau_mem_irreducibleCharacters`,
`TauCeti.HallAlgebra.isCuspidal_greenTau`). This file proves that there are no others. Here a class
function on `GL_n(k)` is cuspidal if its extension by zero to the Hall algebra is, which means that
its Harish-Chandra restrictions vanish (`TauCeti.HallAlgebra.isCuspidal_extendByZero_iff`).

The proof does not count the irreducible characters of `GL_n(k)`. Let `χ` be an irreducible
cuspidal character, and `L` the extension of `k` of degree `n`.

* In rank `n`, `χ` agrees with `C_η` for a function `η`, which restricts to a Galois invariant
  function on `Lˣ` (`TauCeti.HallAlgebra.IsCuspidal.exists_rankPart_eq_rankPart_greenCuspidal`), and
  `1 = ⟨χ, χ⟩ = n ‖η‖²`. Let `a(u)` be the mean over `z ∈ Lˣ` of `conj (η z) θ_u(z)`, where
  `θ_u`, for `u ∈ Lˣ`, runs over the characters of `Lˣ`.
* Pairing `χ` with the virtual characters `B · μ`, for `B(g)` the sum of `θ_u` over the eigenvalues
  of `⋀ᵐ g`, shows that the sum of `a(∏ σ ∈ S, σ u)` over the subsets `S` of the Galois group with
  `m` elements is an integer. So the sum of `a` over the Galois orbit of `u` is an integer
  (`TauCeti.index_nsmul_apply_prod_smul_mem`).
* Some `a(u)` is not zero, and by the Cauchy–Schwarz inequality `1 ≤ ‖η‖² |orbit of u|`. So the
  orbit of `u` has `n` elements, the minimal polynomial `P` of `u` has degree `n`, and
  `⟨χ, τ_P⟩ = ± n a(u)` is not zero, whence `χ = τ_P`.

## Main results

* `TauCeti.HallAlgebra.bijOn_toClassFunction_greenTau`: `P ↦ τ_P` is a bijection from the monic
  irreducible polynomials `P ≠ X` of degree `n` onto the irreducible cuspidal characters of
  `GL_n(k)`.
* `TauCeti.HallAlgebra.ncard_cuspidal_irreducibleCharacters`: the number of irreducible cuspidal
  characters of `GL_n(k)` is the number of these polynomials.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447, for the characters `τ_P` and the classification. The argument by exterior powers
  used here is not taken from that paper.
-/

public section

open Module Polynomial TauCeti.SimilarityClass ComplexConjugate MulAction Matrix
open scoped BigOperators

namespace TauCeti.HallAlgebra

section Pairing

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {n : ℕ}

/-- The inner product in rank `n` depends only on the part of rank `n`. -/
private theorem rankInner_eq_of_rankPart_eq {F F' : HallAlgebra k}
    (h : rankPart n F = rankPart n F') (G : HallAlgebra k) :
    rankInner n F G = rankInner n F' G := by
  simpa using congrArg (rankInner n · G) h

/-- The inner product in rank `n` depends only on the part of rank `n` of its right argument. -/
private theorem rankInner_eq_of_rankPart_eq_right {G G' : HallAlgebra k}
    (h : rankPart n G = rankPart n G') (F : HallAlgebra k) :
    rankInner n F G = rankInner n F G' := by
  simpa using congrArg (rankInner n F ·) h

end Pairing

section Torus

variable {k L K : Type*} [Field k] [Field L] [Finite L] [Algebra k L] [Field K] [Algebra L K]

omit [Finite L] in
/-- A unit of `L` maps to a `(|L| - 1)`-th root of unity in `K`. -/
private theorem algebraMap_pow_natCard_sub_one (u : Lˣ) :
    algebraMap L K u ^ (Nat.card L - 1) = 1 :=
  ((algebraMap L K : L →* K).comp (Units.coeHom L)).apply_pow_eq_one_of_card_eq
    (Nat.card_units L) u

variable [Fintype Lˣ]

/-- The conjugate of the coefficient at `θ_u` of the Fourier expansion of a function `f` on `Lˣ`,
that is the mean over `z` of `conj (f z) θ_u(z)`. -/
private noncomputable def torusCoeff (T : MulChar K ℂ) (f : Lˣ → ℂ) (u : Lˣ) : ℂ :=
  𝔼 z : Lˣ, conj (f z) * T.thetaCharHom u (z : L)

variable {T : MulChar K ℂ} {f : Lˣ → ℂ} {u v : Lˣ}

/-- The Fourier coefficients of a Galois invariant function are Galois invariant. -/
private theorem torusCoeff_smul [Finite k] (hf : ∀ (σ : Gal(L/k)) (z : Lˣ), f (σ • z) = f z)
    (σ : Gal(L/k)) (u : Lˣ) : torusCoeff T f (σ • u) = torusCoeff T f u := by
  refine Fintype.expect_equiv (MulAction.toPerm σ) _ _ fun z ↦ ?_
  rw [MulChar.thetaCharHom_smul_apply, toPerm_apply, hf, AlgEquiv.smul_units_def, Units.coe_map,
    MonoidHom.coe_ofClass]

/-- If the sums of the Fourier coefficients of a Galois invariant function at the products of `m`
distinct conjugates of `u` are integers for all `m` and `u`, then so is the sum of its coefficients
over each Galois orbit. -/
private theorem exists_index_stabilizer_mul_torusCoeff_eq [Finite k] [Fintype Gal(L/k)]
    (hf : ∀ (σ : Gal(L/k)) (z : Lˣ), f (σ • z) = f z)
    (h : ∀ (m : ℕ) (u : Lˣ), ∃ z : ℤ,
      ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset Gal(L/k)),
        torusCoeff T f (∏ σ ∈ S, σ • u) = z) (u : Lˣ) :
    ∃ z : ℤ, ((stabilizer Gal(L/k) u).index : ℂ) * torusCoeff T f u = z := by
  let _ := Fintype.ofFinite (stabilizer Gal(L/k) u)
  obtain ⟨v, hv⟩ := FiniteField.exists_prod_smul_eq_of_forall_smul_eq
    (H := stabilizer Gal(L/k) u) (u := u) fun _ hσ ↦ mem_stabilizer_iff.1 hσ
  obtain ⟨z, hz⟩ := index_nsmul_apply_prod_smul_mem (Int.castAddHom ℂ).range (torusCoeff_smul hf)
    (fun m x ↦ (h m x).imp fun _ ↦ Eq.symm) (stabilizer Gal(L/k) u) v
  rw [hv] at hz
  exact ⟨z, by rw [← nsmul_eq_mul, ← hz, Int.coe_castAddHom]⟩

/-- The characters `θ_u` of `Lˣ` are orthonormal. -/
private theorem expect_conj_thetaCharHom_mul [Decidable (u = v)]
    (hT : Set.InjOn T {x | x ^ (Nat.card L - 1) = 1}) :
    𝔼 z : Lˣ, conj (T.thetaCharHom u (z : L)) * T.thetaCharHom v (z : L) =
      if u = v then 1 else 0 := by
  classical
  have := T.expect_units_conj_thetaChar_mul_thetaChar (algebraMap L K : L →* K)
    (algebraMap L K).injective hT (algebraMap_pow_natCard_sub_one u)
    (algebraMap_pow_natCard_sub_one v)
  simpa [Units.ext_iff] using this

/-- A nonzero function on `Lˣ` has a nonzero Fourier coefficient. -/
private theorem exists_torusCoeff_ne_zero (hT : Set.InjOn T {x | x ^ (Nat.card L - 1) = 1})
    (hf : f ≠ 0) : ∃ u : Lˣ, torusCoeff T f u ≠ 0 := by
  classical
  by_contra! h
  refine hf (funext fun w ↦ ?_)
  have hcomm (u z : Lˣ) : T.thetaCharHom u (z : L) = T.thetaCharHom z (u : L) := by
    simpa only [MulChar.thetaCharHom_apply] using
      T.thetaChar_comm (Nat.sub_ne_zero_of_lt Finite.one_lt_card)
        (algebraMap_pow_natCard_sub_one u) (algebraMap_pow_natCard_sub_one z)
  have key : 𝔼 u : Lˣ, conj (T.thetaCharHom w (u : L)) * torusCoeff T f u =
      𝔼 z : Lˣ, conj (f z) * if w = z then 1 else 0 := by
    simp_rw [torusCoeff, Finset.mul_expect]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun z _ ↦ ?_
    rw [← expect_conj_thetaCharHom_mul (K := K) hT, Finset.mul_expect]
    refine Finset.expect_congr rfl fun u _ ↦ ?_
    rw [hcomm u z]
    ring
  simp only [h, mul_zero, Finset.expect_const_zero, mul_ite, mul_one] at key
  rw [Finset.expect_eq_sum_div_card, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _),
    eq_comm, div_eq_zero_iff] at key
  simpa using key

/-- If the sum of the Fourier coefficients of a Galois invariant function `f` over the orbit of `u`
is a nonzero integer, then `1 ≤ ‖f‖² · |orbit of u|`: this is the Cauchy–Schwarz inequality for `f`
and the sum of the `θ_v` over the orbit. -/
private theorem one_le_expect_mul_index [Finite k]
    (hf : ∀ (σ : Gal(L/k)) (z : Lˣ), f (σ • z) = f z)
    (hT : Set.InjOn T {x | x ^ (Nat.card L - 1) = 1}) (hu : torusCoeff T f u ≠ 0)
    (h : ∃ z : ℤ, ((stabilizer Gal(L/k) u).index : ℂ) * torusCoeff T f u = z) :
    1 ≤ (𝔼 z, ‖f z‖ ^ 2) * (stabilizer Gal(L/k) u).index := by
  classical
  let O : Finset Lˣ := (orbit Gal(L/k) u).toFinset
  have hO : O.card = (stabilizer Gal(L/k) u).index := by
    rw [index_stabilizer, Set.ncard_eq_toFinset_card']
  let Θ (z : Lˣ) : ℂ := ∑ v ∈ O, T.thetaCharHom v (z : L)
  have h₁ : 𝔼 z, conj (f z) * Θ z = (stabilizer Gal(L/k) u).index * torusCoeff T f u := by
    simp_rw [Θ, Finset.mul_sum]
    rw [Finset.expect_sum_comm, ← hO, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    obtain ⟨σ, rfl⟩ := Set.mem_toFinset.1 hv
    exact torusCoeff_smul hf σ u
  have h₂ : 𝔼 z, ‖Θ z‖ ^ 2 = (stabilizer Gal(L/k) u).index := by
    rw [← hO]
    have : 𝔼 z, conj (Θ z) * Θ z = (O.card : ℂ) := by
      simp_rw [Θ, map_sum, Finset.sum_mul_sum]
      rw [Finset.expect_sum_comm]
      simp_rw [Finset.expect_sum_comm, expect_conj_thetaCharHom_mul hT]
      simp
    simp_rw [Complex.conj_mul'] at this
    exact_mod_cast this
  obtain ⟨m, hm⟩ := h
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp [hu, Subgroup.index_ne_zero_of_finite] at hm
  have h₃ : (1 : ℝ) ≤ ‖𝔼 z, conj (f z) * Θ z‖ ^ 2 := by
    rw [h₁, hm, Complex.norm_intCast]
    exact_mod_cast one_le_pow₀ (Int.one_le_abs hm0)
  refine h₃.trans ?_
  rw [← h₂]
  have h₄ : ‖𝔼 z, conj (f z) * Θ z‖ ≤ 𝔼 z, ‖f z‖ * ‖Θ z‖ := by
    refine (RCLike.norm_expect_le (K := ℝ)).trans_eq ?_
    simp
  exact (pow_le_pow_left₀ (norm_nonneg _) h₄ 2).trans
    (Finset.expect_mul_sq_le_sq_mul_sq _ _ _)

end Torus

section Main

attribute [local instance low] Fintype.ofFinite

variable {k K L : Type*} [Field k] [Field K] [Algebra k K] [Field L] [Finite L]
  [Algebra k L] [Algebra L K] [IsScalarTower k L K] {η : K → ℂ}

omit [Finite L] in
/-- A function constant on conjugates over `k` is Galois invariant. -/
private theorem apply_algebraMap_galois (hη : ∀ x y : K, minpoly k x = minpoly k y → η x = η y)
    (σ : Gal(L/k)) (z : L) : η (algebraMap L K (σ z)) = η (algebraMap L K z) :=
  hη _ _ (by rw [minpoly.algebraMap_eq (algebraMap L K).injective,
    minpoly.algebraMap_eq (algebraMap L K).injective, minpoly.algEquiv_eq])

/-- The inner product of Green's cuspidal functions `C_ξ` and `C_η` in rank `[L : k]` is `[L : k]`
times the inner product of `ξ` and `η` on `Lˣ`, if `η` is constant on conjugates over `k`. -/
private theorem rankInner_greenCuspidal_of_forall_minpoly_eq [Fintype k] [DecidableEq k] (ξ : K → ℂ)
    (hη : ∀ x y : K, minpoly k x = minpoly k y → η x = η y) :
    rankInner (finrank k L) (greenCuspidal K ξ : HallAlgebra k) (greenCuspidal K η) =
      finrank k L * 𝔼 z : Lˣ, conj (ξ (algebraMap L K z)) * η (algebraMap L K z) := by
  rw [rankInner_greenCuspidal_greenCuspidal ξ (IsScalarTower.toAlgHom k L K), Finset.mul_expect]
  refine Finset.expect_congr rfl fun z _ ↦ ?_
  have h (i : ℕ) : η (algebraMap L K z ^ Nat.card k ^ i) = η (algebraMap L K z) := by
    rw [← apply_algebraMap_galois hη (FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ i),
      AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, map_pow,
      Nat.card_eq_fintype_card]
  simp only [IsScalarTower.coe_toAlgHom', h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- **Exterior powers give integers.** Let a virtual character `Y` of `GL_n(k)`, `n = [L : k]`,
agree in rank `n` with Green's cuspidal function `C_η`. The sum of the Fourier coefficients of `η`
on `Lˣ` at the products of `m` distinct conjugates of `u` is the inner product of `Y` with the
virtual character `B · μ`, where `B(g)` is the sum of `θ_u` over the eigenvalues of `⋀ᵐ g`. -/
private theorem exists_sum_torusCoeff_eq [Finite k] [IsAlgClosed K] (T : MulChar K ℂ)
    {Y : ClassFunction ℂ (GL (Fin (finrank k L)) k)}
    (hY : Y.val ∈ virtualCharacters ℂ (GL (Fin (finrank k L)) k))
    (hYη : rankPart (finrank k L) (extendByZero (Fin (finrank k L)) Y) =
      rankPart (finrank k L) (greenCuspidal K η)) (m : ℕ) (u : Lˣ) :
    ∃ z : ℤ, ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset Gal(L/k)),
      torusCoeff T (fun z ↦ η (algebraMap L K z)) (∏ σ ∈ S, σ • u) = z := by
  let _ := Fintype.ofFinite k
  let _ := Classical.decEq k
  let θ : MulChar K ℂ := T.thetaChar (Nat.card L - 1) (algebraMap L K u)
  let B : HallAlgebra k := fun c ↦ (((c.charpoly.aroots K).powersetCard m).map
    fun s ↦ θ s.prod).sum
  have hB : ((toClassFunction (fun c ↦ B c * moebius c : HallAlgebra k)
      (Fin (finrank k L))).val) ∈ virtualCharacters ℂ (GL (Fin (finrank k L)) k) := by
    convert mul_mem_virtualCharacters
      (θ.sum_map_powersetCard_aroots_mem_virtualCharacters (k := k) m (Fin (finrank k L)))
      (toClassFunction_mem_virtualCharacters moebius_mem_virtualCharSubring (Fin (finrank k L)))
      using 1
    funext g
    simp only [B, toClassFunction_apply, Pi.mul_apply, charpoly_ofEnd, Matrix.toLin'_apply',
      Matrix.charpoly_mulVecLin]
  obtain ⟨z, hz⟩ := exists_characterPairing_eq_intCast hB hY
  refine ⟨z, ?_⟩
  have h := characterPairing_toClassFunction_eq_rankInner (F := extendByZero _ Y)
    (by rwa [toClassFunction_extendByZero]) (fun c ↦ B c * moebius c)
  rw [toClassFunction_extendByZero, hz, Fintype.card_fin, rankInner_eq_of_rankPart_eq hYη,
    rankInner_greenCuspidal_fun_mul_moebius η (IsScalarTower.toAlgHom k L K)] at h
  rw [h]
  simp only [torusCoeff]
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun z _ ↦ ?_
  rw [← Finset.mul_sum, IsScalarTower.coe_toAlgHom']
  congr 1
  simp only [B, charpoly_ofEnd]
  rw [FiniteField.aroots_charpoly_lmul_eq_map_galois, Multiset.powersetCard_map, Multiset.map_map,
    ← Finset.map_val_val_powersetCard, Multiset.map_map]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [MulChar.thetaCharHom_prod_smul_apply, MulChar.thetaCharHom_apply, map_prod]
  simp only [θ, Function.comp_apply, Finset.prod_map_val]

/-- An irreducible cuspidal character `χ` of `GL_n(k)`, `n = [L : k]`, is not orthogonal to
`C_{θ_u}` for some generator `u` of `L` over `k`. -/
private theorem exists_natDegree_minpoly_eq_and_rankInner_ne_zero [Fintype k] [DecidableEq k]
    [IsAlgClosed K] (T : MulChar K ℂ) (hT : Set.InjOn T {x | x ^ (Nat.card L - 1) = 1})
    {χ : ClassFunction ℂ (GL (Fin (finrank k L)) k)}
    (hχ : χ.val ∈ irreducibleCharacters ℂ (GL (Fin (finrank k L)) k))
    (hχc : (extendByZero (Fin (finrank k L)) χ).IsCuspidal) :
    ∃ u : Lˣ, (minpoly k (u : L)).natDegree = finrank k L ∧
      rankInner (finrank k L) (extendByZero (Fin (finrank k L)) χ)
        (greenCuspidal K (T.thetaChar (Nat.card L - 1) (algebraMap L K u))) ≠ 0 := by
  have hn : finrank k L ≠ 0 := finrank_pos.ne'
  have hχv := irreducibleCharacters_subset_virtualCharacters hχ
  obtain ⟨η, hη, hF⟩ := hχc.exists_rankPart_eq_rankPart_greenCuspidal K hn
  let f (z : Lˣ) : ℂ := η (algebraMap L K z)
  have h_norm : (finrank k L : ℂ) * 𝔼 z, conj (f z) * f z = 1 := by
    have hχ' : ((extendByZero (Fin (finrank k L)) χ).toClassFunction (Fin (finrank k L))).val ∈
        irreducibleCharacters ℂ (GL (Fin (finrank k L)) k) := by
      rwa [toClassFunction_extendByZero]
    have h := rankInner_self_of_mem_irreducibleCharacters hχ'
    rwa [Fintype.card_fin, rankInner_eq_of_rankPart_eq hF, rankInner_eq_of_rankPart_eq_right hF,
      rankInner_greenCuspidal_of_forall_minpoly_eq (L := L) _ hη] at h
  have hf (σ : Gal(L/k)) (z : Lˣ) : f (σ • z) = f z := apply_algebraMap_galois hη σ z
  have hf0 : f ≠ 0 := by
    rintro h
    simp [h] at h_norm
  obtain ⟨u, hu⟩ := exists_torusCoeff_ne_zero hT hf0
  have h_index := one_le_expect_mul_index hf hT hu <|
    exists_index_stabilizer_mul_torusCoeff_eq hf (exists_sum_torusCoeff_eq T hχv hF) u
  refine ⟨u, FiniteField.natDegree_minpoly_eq_finrank_of_le_index_stabilizer ?_, ?_⟩
  · simp_rw [Complex.conj_mul'] at h_norm
    have h_norm' : (finrank k L : ℝ) * 𝔼 z, ‖f z‖ ^ 2 = 1 := by exact_mod_cast h_norm
    have h := mul_le_mul_of_nonneg_left h_index (Nat.cast_nonneg (α := ℝ) (finrank k L))
    rw [← mul_assoc, h_norm', mul_one, one_mul] at h
    exact_mod_cast h
  · rw [rankInner_eq_of_rankPart_eq hF, ← conj_rankInner,
      rankInner_greenCuspidal_of_forall_minpoly_eq _ hη, map_mul, map_natCast]
    refine mul_ne_zero (Nat.cast_ne_zero.2 hn) ?_
    convert hu using 1
    rw [torusCoeff, map_expect]
    refine Finset.expect_congr rfl fun z _ ↦ ?_
    simp [f, mul_comm]

end Main

section Exhaustion

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
  (T : MulChar K ℂ) {n : ℕ}

/-- `exists_eq_toClassFunction_greenTau`, computed with an extension `L` of `k` of degree `n`
embedded in `K`. -/
private theorem exists_eq_toClassFunction_greenTau_of_finrank_eq [Fintype k] {L : Type*}
    [Field L] [Finite L] [Algebra k L] [Algebra L K] [IsScalarTower k L K] (hL : finrank k L = n)
    (hT : Set.InjOn T {x | x ^ (Nat.card k ^ n - 1) = 1}) {χ : ClassFunction ℂ (GL (Fin n) k)}
    (hχ : χ.val ∈ irreducibleCharacters ℂ (GL (Fin n) k))
    (hχc : (extendByZero (Fin n) χ).IsCuspidal) :
    ∃ P ∈ monicIrreduciblesOfDegree k n \ {X}, (greenTau T P).toClassFunction (Fin n) = χ := by
  classical
  subst hL
  have hT' : Set.InjOn T {x | x ^ (Nat.card L - 1) = 1} := by
    rwa [Module.natCard_eq_pow_finrank (K := k)]
  obtain ⟨u, hu, hne⟩ := exists_natDegree_minpoly_eq_and_rankInner_ne_zero (L := L) T hT' hχ hχc
  have hP := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := k) (u : L))
  have hPm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := k) (u : L))
  have hPX : minpoly k (u : L) ≠ X := fun h ↦ u.ne_zero (by simpa [h] using minpoly.aeval k (u : L))
  refine ⟨_, ⟨mem_monicIrreduciblesOfDegree_iff.2 ⟨hPm, hP, hu⟩, hPX⟩, Eq.symm ?_⟩
  rw [← toClassFunction_extendByZero χ]
  refine toClassFunction_eq_of_rankInner_ne_zero (by rwa [toClassFunction_extendByZero])
    (toClassFunction_greenTau_mem_irreducibleCharacters T hP
      (hP.coeff_zero_ne_zero_of_ne_X hPm hPX) (by rwa [hu]) (by rw [Fintype.card_fin, hu])) ?_
  have hx : aeval (algebraMap L K u) (minpoly k (u : L)) = 0 := by
    rw [aeval_algebraMap_apply, minpoly.aeval, map_zero]
  rw [Fintype.card_fin, greenTau_eq T hP hx, hu, rankInner_smul_right, rankInner_rankPart_right,
    ite_eq_left rfl, ← Module.natCard_eq_pow_finrank]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hne

/-- Every irreducible cuspidal character of `GL_n(k)`, `n ≠ 0`, is the restriction of Green's `τ_P`
for a monic irreducible `P ≠ X` of degree `n`. -/
private theorem exists_eq_toClassFunction_greenTau [Fintype k] (hn : n ≠ 0)
    (hT : Set.InjOn T {x | x ^ (Nat.card k ^ n - 1) = 1}) {χ : ClassFunction ℂ (GL (Fin n) k)}
    (hχ : χ.val ∈ irreducibleCharacters ℂ (GL (Fin n) k))
    (hχc : (extendByZero (Fin n) χ).IsCuspidal) :
    ∃ P ∈ monicIrreduciblesOfDegree k n \ {X}, (greenTau T P).toClassFunction (Fin n) = χ := by
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  have : NeZero n := ⟨hn⟩
  let φ : FiniteField.Extension k (ringChar k) n →ₐ[k] K := IsAlgClosed.lift
  let _ : Algebra (FiniteField.Extension k (ringChar k) n) K := φ.toAlgebra
  have : IsScalarTower k (FiniteField.Extension k (ringChar k) n) K := .of_algHom φ
  exact exists_eq_toClassFunction_greenTau_of_finrank_eq T
    (FiniteField.finrank_extension k (ringChar k) n) hT hχ hχc

/-- **The irreducible cuspidal characters of `GL_n(𝔽_q)`.** Let `K` be an algebraically closed
extension of the finite field `k`, let `n ≠ 0`, and let `T : MulChar K ℂ` be injective on the
`(|k| ^ n - 1)`-th roots of unity. Then `P ↦ τ_P|_{GL_n(k)}` is a bijection from the monic
irreducible polynomials `P ≠ X` of degree `n` over `k` onto the irreducible characters of `GL_n(k)`
that are cuspidal, that is (`isCuspidal_extendByZero_iff`), whose Harish-Chandra restrictions to all
proper Levi subgroups `GL_{m₁}(k) × GL_{m₂}(k)` vanish. For `n = 0` this fails: the trivial
character of the trivial group is cuspidal, and there are no irreducible polynomials of degree `0`.
-/
theorem bijOn_toClassFunction_greenTau [Fintype k] (hn : n ≠ 0)
    (hT : Set.InjOn T {x | x ^ (Nat.card k ^ n - 1) = 1}) :
    Set.BijOn (fun P : k[X] ↦ (greenTau T P).toClassFunction (Fin n))
      (monicIrreduciblesOfDegree k n \ {X})
      {χ | χ.val ∈ irreducibleCharacters ℂ (GL (Fin n) k) ∧
        (extendByZero (Fin n) χ).IsCuspidal} := by
  classical
  refine ⟨fun P ⟨hP, hPX⟩ ↦ ?_, fun P ⟨hP, hPX⟩ Q ⟨hQ, hQX⟩ h ↦ ?_,
    fun χ ⟨hχ, hχc⟩ ↦ exists_eq_toClassFunction_greenTau T hn hT hχ hχc⟩
  · obtain ⟨hPm, hP, hPn⟩ := mem_monicIrreduciblesOfDegree_iff.1 hP
    exact ⟨toClassFunction_greenTau_mem_irreducibleCharacters T hP
      (hP.coeff_zero_ne_zero_of_ne_X hPm hPX) (by rwa [hPn]) (by rw [Fintype.card_fin, hPn]),
      (isCuspidal_greenTau T P).extendByZero_toClassFunction n⟩
  obtain ⟨hPm, hPi, rfl⟩ := mem_monicIrreduciblesOfDegree_iff.1 hP
  obtain ⟨hQm, hQi, _⟩ := mem_monicIrreduciblesOfDegree_iff.1 hQ
  have hP0 := hPi.coeff_zero_ne_zero_of_ne_X hPm hPX
  have hQ0 := hQi.coeff_zero_ne_zero_of_ne_X hQm hQX
  refine eq_of_toClassFunction_labelChar_eq (n := Fin P.natDegree) T (fun S hS hSP ↦ ?_)
    (fun S hS _ ↦ IsAlgClosed.exists_aeval_eq_zero K S hS.degree_pos.ne') hPm hPi.squarefree hP0
    (by simp) hQm hQ0 ?_
  · rwa [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (hS.associated_of_dvd hPi hSP))]
  · rwa [labelChar_eq_greenTau T hPi, labelChar_eq_greenTau T hQi]

/-- **The number of irreducible cuspidal characters of `GL_n(𝔽_q)`**, `n ≠ 0`, is the number of
monic irreducible polynomials of degree `n` over `𝔽_q` other than `X`. -/
theorem ncard_cuspidal_irreducibleCharacters (k : Type*) [Field k] [Fintype k] {n : ℕ}
    (hn : n ≠ 0) :
    {χ : ClassFunction ℂ (GL (Fin n) k) | χ.val ∈ irreducibleCharacters ℂ (GL (Fin n) k) ∧
      (extendByZero (Fin n) χ).IsCuspidal}.ncard = (monicIrreduciblesOfDegree k n \ {X}).ncard := by
  obtain ⟨T, hT⟩ := MulChar.exists_injective_algebraicClosure k ℂ
  exact (bijOn_toClassFunction_greenTau T hn hT.injOn).ncard_eq.symm

end Exhaustion

end TauCeti.HallAlgebra
