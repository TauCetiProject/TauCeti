/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.FunLike.Fintype
import TauCeti.LinearAlgebra.Basis.Card
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.DirectSum.Basis
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# The number of diagonalizable matrices over a finite field

An endomorphism `f` of a finite-dimensional vector space `V` is diagonalizable when its eigenspaces
span `V`. This file counts the diagonalizable endomorphisms and matrices over a finite field.

Let `a i` be distinct scalars and `k i` natural numbers with `∑ i, k i = dim V`. A basis of `V`
indexed by `Σ i, Fin (k i)` determines the endomorphism that acts on the basis vector `⟨i, j⟩` as
the scalar `a i`, and its eigenspace for `a i` has dimension `k i`. Conversely, let `f` be an
endomorphism with eigenspaces of these dimensions. Then `V` is the direct sum of the eigenspaces,
and the bases of `V` that determine `f` correspond to the families of bases of the eigenspaces.
There are `|GL_{dim V}|` bases in all and `∏ i, |GL_{k i}|` of them for each `f`, which gives the
number of such `f`. Summing over `k` gives the number of diagonalizable endomorphisms with
eigenvalues among the `a i`, and the sums over `k` are the coefficients of a power of a power
series.

The statements are for every field, with cardinalities given by `Nat.card`; over an infinite field
they reduce to identities between `0` and `1`.

## Main results

* `Module.End.iSup_eigenspace_eq_top_iff_sum_finrank_eq`: the eigenspaces for finitely many distinct
  scalars span `V` exactly when their dimensions add up to `dim V`.
* `TauCeti.natCard_finrank_eigenspace_eq_mul_prod_natCard_GL`: the endomorphisms whose eigenspaces
  for the distinct scalars `a i` have dimensions `k i` with `∑ i, k i = dim V` number
  `|GL_{dim V}| / ∏ i, |GL_{k i}|`.
* `TauCeti.natCard_iSup_eigenspace_eq_top_div_natCard_GL`: the number of diagonalizable
  endomorphisms with eigenvalues among the `a i`, divided by `|GL_{dim V}|`, is the sum of
  `∏ i, 1 / |GL_{k i}|` over all `k` with `∑ i, k i = dim V`.
* `TauCeti.diagonalizable_genFun`: over a field with `q` elements, the numbers `dₙ` of
  diagonalizable `n × n` matrices satisfy `∑ₙ dₙ Xⁿ / |GLₙ| = (∑ₖ Xᵏ / |GLₖ|) ^ q`.
* `TauCeti.mk_natCard_iSup_eigenspace_toLin'_eq_top_div_natCard_GL`: the same identity for the
  matrices that are diagonalizable with eigenvalues in a set `S` of scalars, with exponent `|S|`.
  For `S = {0}ᶜ` these are the invertible diagonalizable matrices.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Corollary 1.10.6.
* K. E. Morrison, *Integer sequences and matrices over finite fields*, J. Integer Seq. **9** (2006),
  Article 06.2.1, §1.9 and Theorem 2.3.
* The generating function is formalized as `diagonalizable_genFun` in
  `EnumerativeCombinatorics/FiniteFieldMatrix/Diagonalizable.lean` of
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0, by Colin Defant). The name and the
  statement of `TauCeti.diagonalizable_genFun` follow that file. Its proof there specializes the
  cycle index of the matrix algebra; the proof here is the direct count described above.
-/

public section

open Module Module.End

namespace TauCeti

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- For distinct scalars `a i`, finite in number, the eigenspaces of an endomorphism `f` of a
finite-dimensional space `V` for the `a i` span `V` if and only if their dimensions add up to
`dim V`. -/
theorem _root_.Module.End.iSup_eigenspace_eq_top_iff_sum_finrank_eq [Fintype ι]
    [FiniteDimensional K V] (f : Module.End K V) {a : ι → K} (ha : Function.Injective a) :
    ⨆ i, f.eigenspace (a i) = ⊤ ↔ ∑ i, finrank K (f.eigenspace (a i)) = finrank K V := by
  have hind : iSupIndep fun i ↦ f.eigenspace (a i) := f.eigenspaces_iSupIndep.comp ha
  rw [← finrank_iSup_eq_sum_finrank_of_iSupIndep hind]
  exact ⟨fun htop ↦ by rw [htop, finrank_top], Submodule.eq_top_of_finrank_eq⟩

section Frames

variable {a : ι → K} {k : ι → ℕ}

/-- The endomorphism of `V` acting on the basis vector `b ⟨i, j⟩` as the scalar `a i`. -/
private noncomputable def diagonalEnd (a : ι → K) (b : Basis (Σ i, Fin (k i)) K V) :
    Module.End K V :=
  b.constr K fun x ↦ a x.1 • b x

private theorem diagonalEnd_apply_basis (b : Basis (Σ i, Fin (k i)) K V) (x : Σ i, Fin (k i)) :
    diagonalEnd a b (b x) = a x.1 • b x := by
  simp [diagonalEnd]

private theorem finrank_eigenspace_diagonalEnd (ha : Function.Injective a)
    (b : Basis (Σ i, Fin (k i)) K V) (i : ι) :
    finrank K ((diagonalEnd a b).eigenspace (a i)) = k i := by
  rw [b.finrank_eigenspace_eq_card (diagonalEnd_apply_basis b)]
  simp only [ha.eq_iff]
  rw [Nat.card_congr (Equiv.sigmaSubtype i), Nat.card_fin]

/-- A basis of `V` indexed by `Σ i, Fin (k i)` amounts to an endomorphism whose eigenspace for each
`a i` has dimension `k i`, together with a basis of `V` consisting of eigenvectors for these
scalars. -/
private noncomputable def basisEquivSigma (ha : Function.Injective a) :
    Basis (Σ i, Fin (k i)) K V ≃
      Σ f : {f : Module.End K V // ∀ i, finrank K (f.eigenspace (a i)) = k i},
        {b : Basis (Σ i, Fin (k i)) K V // ∀ x, b x ∈ f.val.eigenspace (a x.1)} where
  toFun b := ⟨⟨diagonalEnd a b, finrank_eigenspace_diagonalEnd ha b⟩, b,
    fun x ↦ mem_eigenspace_iff.2 (diagonalEnd_apply_basis b x)⟩
  invFun p := p.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨f, hf⟩, b, hb⟩
    obtain rfl : diagonalEnd a b = f := b.ext fun x ↦ by
      rw [diagonalEnd_apply_basis, mem_eigenspace_iff.1 (hb x)]
    rfl

/-- **Endomorphisms with eigenspaces of given dimensions.** Let `a i` be distinct scalars and `k i`
natural numbers with `∑ i, k i = dim V`. The endomorphisms of `V` whose eigenspace for `a i` has
dimension `k i` for every `i`, multiplied by `∏ i, |GL_{k i}|`, number `|GL_{dim V}|`. For such an
endomorphism `V` is the direct sum of these eigenspaces, and `a i` with `k i = 0` is not an
eigenvalue. The cardinalities are `Nat.card`, so that infinite ones are `0`. -/
theorem natCard_finrank_eigenspace_eq_mul_prod_natCard_GL [Fintype ι] [FiniteDimensional K V]
    (ha : Function.Injective a) (hk : ∑ i, k i = finrank K V) :
    Nat.card {f : Module.End K V // ∀ i, finrank K (f.eigenspace (a i)) = k i} *
        ∏ i, Nat.card (GL (Fin (k i)) K) =
      Nat.card (GL (Fin (finrank K V)) K) := by
  classical
  let e : (Σ i, Fin (k i)) ≃ Fin (finrank K V) := Fintype.equivFinOfCardEq (by simp [hk])
  have hfiber (f : {f : Module.End K V // ∀ i, finrank K (f.eigenspace (a i)) = k i}) :
      Nonempty ({b : Basis (Σ i, Fin (k i)) K V // ∀ x, b x ∈ f.val.eigenspace (a x.1)} ≃
        ∀ i, GL (Fin (k i)) K) :=
    have hint : DirectSum.IsInternal fun i ↦ f.val.eigenspace (a i) :=
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        (f.val.eigenspaces_iSupIndep.comp ha)
        ((f.val.iSup_eigenspace_eq_top_iff_sum_finrank_eq ha).2 (by simp [f.property, hk]))
    ⟨hint.collectedBasisEquiv.symm.trans <| .piCongrRight fun i ↦
      let b := finBasisOfFinrankEq K _ (f.property i)
      b.linearAutEquiv.symm.trans b.toGL.toEquiv⟩
  calc
    _ = Nat.card (Basis (Σ i, Fin (k i)) K V) := by
      rw [← Nat.card_pi, ← Nat.card_prod]
      exact Nat.card_congr ((basisEquivSigma ha).trans <|
        (Equiv.sigmaCongrRight fun f ↦ (hfiber f).some).trans (Equiv.sigmaEquivProd _ _)).symm
    _ = Nat.card (GL (Fin (finrank K V)) K) := by
      rw [((finBasis K V).reindex e.symm).natCard_eq_natCard_GL]
      exact Nat.card_congr (Matrix.GeneralLinearGroup.reindex K e).toEquiv

end Frames

/-- The endomorphisms of `V` whose eigenspaces for the distinct scalars `a i` span `V`, sorted by
the dimensions of these eigenspaces. -/
private theorem natCard_iSup_eigenspace_eq_top_eq_sum [Finite V] [Fintype ι] [DecidableEq ι]
    {a : ι → K} (ha : Function.Injective a) :
    Nat.card {f : Module.End K V // ⨆ i, f.eigenspace (a i) = ⊤} =
      ∑ k ∈ Finset.univ.finsuppAntidiag (finrank K V),
        Nat.card {f : Module.End K V // ∀ i, finrank K (f.eigenspace (a i)) = k i} := by
  classical
  have : Finite (Module.End K V) := FunLike.finite _
  let := Fintype.ofFinite (Module.End K V)
  let dims (f : Module.End K V) : ι →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i ↦ finrank K (f.eigenspace (a i))
  have hdims (f : Module.End K V) : ⨆ i, f.eigenspace (a i) = ⊤ ↔
      dims f ∈ Finset.univ.finsuppAntidiag (finrank K V) := by
    simp [dims, f.iSup_eigenspace_eq_top_iff_sum_finrank_eq ha]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (f := dims) fun f hf ↦
      (hdims f).1 (Finset.mem_filter_univ f |>.1 hf)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
  congr 1
  ext f
  have hf : dims f = k ↔ ∀ i, finrank K (f.eigenspace (a i)) = k i := by
    simp [dims, Finsupp.ext_iff]
  rw [Finset.mem_filter_univ, Finset.mem_filter_univ, ← hf, hdims, and_iff_right_iff_imp]
  exact fun h ↦ h ▸ hk

/-- Over an infinite field, `Nat.card (GL (Fin n) K)` is `1` for `n = 0` and `0` otherwise. -/
private theorem natCast_natCard_GL_eq_ite [Infinite K] (n : ℕ) :
    (Nat.card (GL (Fin n) K) : ℚ) = if n = 0 then 1 else 0 := by
  split_ifs with hn <;> simp [natCard_GL, hn]

/-- **Diagonalizable endomorphisms with eigenvalues among given scalars.** For distinct scalars
`a i`, the number of endomorphisms of `V` whose eigenspaces for the `a i` span `V`, divided by
`|GL_{dim V}|`, is the sum of `∏ i, 1 / |GL_{k i}|` over the families `k` of natural numbers with
`∑ i, k i = dim V`. Over an infinite field both sides are `0` unless `V = 0`. -/
theorem natCard_iSup_eigenspace_eq_top_div_natCard_GL [Fintype ι] [DecidableEq ι]
    [FiniteDimensional K V] {a : ι → K} (ha : Function.Injective a) :
    (Nat.card {f : Module.End K V // ⨆ i, f.eigenspace (a i) = ⊤} : ℚ) /
        Nat.card (GL (Fin (finrank K V)) K) =
      ∑ k ∈ (Finset.univ : Finset ι).finsuppAntidiag (finrank K V),
        ∏ i, 1 / (Nat.card (GL (Fin (k i)) K) : ℚ) := by
  by_cases hV : Finite V
  · have hGL : (Nat.card (GL (Fin (finrank K V)) K) : ℚ) ≠ 0 := by
      have : Finite (Basis (Fin (finrank K V)) K V) := .of_injective _ DFunLike.coe_injective
      have : Nonempty (Basis (Fin (finrank K V)) K V) := ⟨finBasis K V⟩
      rw [← (finBasis K V).natCard_eq_natCard_GL]
      exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
    rw [natCard_iSup_eigenspace_eq_top_eq_sum ha, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have h := congrArg (Nat.cast (R := ℚ)) (natCard_finrank_eigenspace_eq_mul_prod_natCard_GL
      (V := V) ha (Finset.mem_finsuppAntidiag.1 hk).1)
    rw [Nat.cast_mul, Nat.cast_prod] at h
    rw [Finset.prod_div_distrib, Finset.prod_const_one, div_eq_div_iff hGL, one_mul, h]
    exact right_ne_zero_of_mul (h ▸ hGL)
  · have : Infinite K := by
      by_contra hK
      have := not_infinite_iff_finite.1 hK
      exact hV (Module.finite_of_finite K)
    have hn : finrank K V ≠ 0 := fun h ↦
      hV (have := finrank_zero_iff.1 h; inferInstance)
    rw [natCast_natCard_GL_eq_ite, ite_eq_right hn, div_zero]
    refine (Finset.sum_eq_zero fun k hk ↦ ?_).symm
    obtain ⟨i, hi, hki⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      ((Finset.mem_finsuppAntidiag.1 hk).1.trans_ne hn)
    exact Finset.prod_eq_zero hi (by rw [natCast_natCard_GL_eq_ite, ite_eq_right hki, div_zero])

open Matrix PowerSeries

/-- **The generating function of diagonalizable matrices with eigenvalues in a set `S`.** In
`ℚ⟦X⟧`, `∑ₙ dₙ(S) Xⁿ / |GLₙ(K)| = (∑ₖ Xᵏ / |GLₖ(K)|) ^ |S|`, where `dₙ(S)` is the number of `n × n`
matrices `M` over `K` such that `Kⁿ` is spanned by eigenvectors of `M` with eigenvalues in `S`.
Over an infinite field both sides are `1`, by the convention that infinite cardinalities are `0`. -/
theorem mk_natCard_iSup_eigenspace_toLin'_eq_top_div_natCard_GL (S : Set K) :
    PowerSeries.mk (fun n ↦ (Nat.card {M : Matrix (Fin n) (Fin n) K //
        ⨆ μ : S, eigenspace (toLin' M) (μ : K) = ⊤} : ℚ) / Nat.card (GL (Fin n) K)) =
      (PowerSeries.mk fun k ↦ 1 / (Nat.card (GL (Fin k) K) : ℚ)) ^ Nat.card S := by
  classical
  rcases finite_or_infinite K with _ | _
  · let := Fintype.ofFinite S
    ext n
    have h := natCard_iSup_eigenspace_eq_top_div_natCard_GL (V := Fin n → K)
      (Subtype.val_injective (p := (· ∈ S)))
    rw [finrank_fin_fun] at h
    have hM : Nat.card {M : Matrix (Fin n) (Fin n) K // ⨆ μ : S, eigenspace (toLin' M) μ = ⊤} =
        Nat.card {f : Module.End K (Fin n → K) // ⨆ μ : S, f.eigenspace μ = ⊤} :=
      Nat.card_congr (toLin'.toEquiv.subtypeEquiv fun M ↦ by rw [LinearEquiv.coe_toEquiv])
    have hpow : (PowerSeries.mk fun k ↦ 1 / (Nat.card (GL (Fin k) K) : ℚ)) ^ Nat.card S =
        ∏ _i : S, PowerSeries.mk fun k ↦ 1 / (Nat.card (GL (Fin k) K) : ℚ) := by
      rw [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]
    rw [coeff_mk, hM, h, hpow, coeff_prod]
    simp only [coeff_mk]
  · have hone : (PowerSeries.mk fun k ↦ 1 / (Nat.card (GL (Fin k) K) : ℚ)) = 1 := by
      ext n
      by_cases hn : n = 0 <;> simp [natCast_natCard_GL_eq_ite, coeff_one, hn]
    rw [hone, one_pow]
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Subsingleton.elim _ (⊤ : Submodule K (Fin 0 → K))]
    · simp [natCast_natCard_GL_eq_ite, coeff_one, hn]

/-- **The generating function of diagonalizable matrices.** With `dₙ` the number of `n × n`
matrices `M` over a field with `q` elements such that `Kⁿ` is spanned by eigenvectors of `M`,
`∑ₙ dₙ Xⁿ / |GLₙ(K)| = (∑ₖ Xᵏ / |GLₖ(K)|) ^ q` in `ℚ⟦X⟧`. Over an infinite field both sides are
`1`, by the convention that infinite cardinalities are `0`. -/
theorem diagonalizable_genFun (K : Type*) [Field K] :
    PowerSeries.mk (fun n ↦ (Nat.card {M : Matrix (Fin n) (Fin n) K //
        ⨆ μ : K, eigenspace (toLin' M) μ = ⊤} : ℚ) / Nat.card (GL (Fin n) K)) =
      (PowerSeries.mk fun k ↦ 1 / (Nat.card (GL (Fin k) K) : ℚ)) ^ Nat.card K := by
  simpa [iSup_subtype] using
    mk_natCard_iSup_eigenspace_toLin'_eq_top_div_natCard_GL (Set.univ : Set K)

end TauCeti
