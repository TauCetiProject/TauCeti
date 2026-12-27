/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Representation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Galois.Basic
-- Proof-only: the square of an automorphism fixes every endomorphism.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Galois.ComplexMultiplication
-- Proof-only: automorphisms fixing every endomorphism commute on the Tate module.
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.ComplexMultiplication
-- Proof-only: commutators in the kernel of a homomorphism.
import TauCeti.GroupTheory.Commutator.Basic
-- Proof-only: opposite transvections commute exactly when their coefficients multiply to zero.
import TauCeti.LinearAlgebra.Matrix.Transvection.Pow

/-!
# Complex multiplication and the Galois action on torsion

Let `W` be an elliptic curve over a field `F` of characteristic zero with geometric complex
multiplication, `K` a separably closed extension of `F` and `n ≠ 0`. The automorphisms of `K / F`
fixing every endomorphism of `W⁄K` commute with a non-scalar operator on each Tate module `T_ℓ E`,
which has rank two, so they commute with each other there, and hence on the torsion `E[n]`. They
form a subgroup of index at most two, so the image of the Galois action on `E[n]` has an abelian
subgroup of index at most two. In particular the squares of any two elements of the image commute,
and so do any two elements of odd order.

Read backwards, this is a criterion for a curve *not* to have complex multiplication: it is enough
to find in the image two elements whose squares do not commute, for instance two opposite
transvections `[[1, x], [0, 1]]` and `[[1, 0], [y, 1]]` with `4 x y ≠ 0`. In OpenAI's *Modularity of
elliptic curves over imaginary quadratic fields* this shows that the auxiliary elliptic curve `A_t`
of the prime switch has no complex multiplication, the two transvections coming from the monodromy
of a family of curves. The representation there is the residual étale `H¹`, the dual of `E[p]` with
coefficients extended to a field of characteristic `p`. To cover such representations, the results
are stated for every homomorphism on the Galois group, or every representation of it, which is
trivial on the automorphisms acting trivially on `E[n]`. For the dual of `E[n]` this condition is
`Representation.ker_le_ker_dual`.

The same argument shows that the image of the Galois action on the `n`-torsion of a curve with
complex multiplication does not contain `SL₂(ℤ/n)` for `n ≥ 3`. So the hypothesis that there is no
geometric complex multiplication cannot be omitted from Serre's open image theorem.

## Main results

* `WeierstrassCurve.commute_torsionGaloisRepresentation_of_mem_ker`: if some endomorphism is not an
  integer, the automorphisms fixing every endomorphism commute on `E[n]`.
* `WeierstrassCurve.HasGeometricCM.commute_map_sq` and
  `WeierstrassCurve.HasGeometricCM.commute_map_of_odd_orderOf`: for a curve with geometric complex
  multiplication in characteristic zero, the squares of two elements of the image commute, and so do
  two elements of odd order.
* `WeierstrassCurve.not_hasGeometricCM_of_toMatrix_eq_transvection`: two opposite transvections in
  the image exclude geometric complex multiplication.
* `WeierstrassCurve.not_hasGeometricCM_of_forall_exists_toMatrix_eq`: an image containing `SL₂`
  excludes geometric complex multiplication.

## References

* OpenAI, *Modularity of elliptic curves over imaginary quadratic fields*, 4 October 2026,
  Proposition 8.4, pp. 23–25.
* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*, Invent.
  Math. 15 (1972), 259–331, §4.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, II.2.
-/

public section

open TauCeti.Isogeny
open scoped WeierstrassCurve commutatorElement

namespace WeierstrassCurve

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [IsSepClosed K] [DecidableEq K]
  {W : WeierstrassCurve F} [W.IsElliptic] {n : ℕ}

/-- **The automorphisms fixing every endomorphism commute on torsion**: if some endomorphism of
`W⁄K` is not an integer, `K` is separably closed and `n` is invertible in `K`, two automorphisms of
`K / F` fixing every endomorphism of `W⁄K` commute on `E[n]`. -/
theorem commute_torsionGaloisRepresentation_of_mem_ker (hn : (n : K) ≠ 0)
    {f : Hom (W⁄K).toAffine (W⁄K).toAffine}
    (hf : f ∉ Set.range ((↑) : ℤ → Hom (W⁄K).toAffine (W⁄K).toAffine)) {σ τ : K ≃ₐ[F] K}
    (hσ : σ ∈ (Hom.galoisAction K W).ker) (hτ : τ ∈ (Hom.galoisAction K W).ker) :
    Commute (W.torsionGaloisRepresentation K n σ) (W.torsionGaloisRepresentation K n τ) := by
  rw [← MonoidHom.commutatorElement_mem_ker_iff, MonoidHom.mem_ker,
    torsionGaloisRepresentation_eq_one_iff]
  intro P hP
  -- the commutator fixes `E[ℓ ^ k]` for each prime `ℓ ∣ n`, since it acts trivially on `T_ℓ E`
  have hprime : ∀ ℓ ∈ n.primeFactors, ∀ k, ∀ Q : (W⁄K).toAffine.Point, ℓ ^ k • Q = 0 →
      Affine.Point.map ⁅σ, τ⁆.toAlgHom Q = Q := fun ℓ hℓ ↦ by
    have : Fact ℓ.Prime := ⟨Nat.prime_of_mem_primeFactors hℓ⟩
    have hℓK : (ℓ : K) ≠ 0 := fun h ↦ hn <| by
      obtain ⟨m, rfl⟩ := Nat.dvd_of_mem_primeFactors hℓ
      rw [Nat.cast_mul, h, zero_mul]
    exact (W.tateModuleGaloisRepresentation_eq_one_iff hℓK).mp <|
      (MonoidHom.commutatorElement_mem_ker_iff _).mpr
        (commute_tateModuleGaloisRepresentation_of_mem_ker W ℓ hℓK hf hσ hτ)
  -- and these subgroups generate `E[n]`
  have hle : Submodule.torsionBy ℤ (W⁄K).toAffine.Point
      (∏ ℓ ∈ n.primeFactors, ((ℓ ^ n.factorization ℓ : ℕ) : ℤ)) ≤
      LinearMap.eqLocus (Affine.Point.map (W' := W) ⁅σ, τ⁆.toAlgHom).toIntLinearMap
        LinearMap.id := by
    rw [← Submodule.iSup_torsionBy_eq_torsionBy_prod fun ℓ hℓ ℓ' hℓ' hne ↦
      Nat.isCoprime_iff_coprime.mpr (Nat.coprime_pow_primes _ _
        (Nat.prime_of_mem_primeFactors hℓ) (Nat.prime_of_mem_primeFactors hℓ') hne)]
    exact iSup₂_le fun ℓ hℓ Q hQ ↦ hprime ℓ hℓ _ Q <| by
      rwa [Submodule.mem_torsionBy_iff, natCast_zsmul] at hQ
  refine hle ((Submodule.mem_torsionBy_iff _ _).mpr ?_)
  have hn0 : n ≠ 0 := fun h ↦ hn (by rw [h, Nat.cast_zero])
  rw [← Nat.cast_prod, natCast_zsmul, ← Nat.prod_factorization_eq_prod_primeFactors,
    Nat.prod_factorization_pow_eq_self hn0, hP]

section CharZero

variable [CharZero F]

namespace HasGeometricCM

variable {M : Type*} [Monoid M]

/-- **The Galois image of a curve with complex multiplication is virtually abelian**: let `W` have
geometric complex multiplication over a field `F` of characteristic zero, let `K` be a separably
closed extension of `F` and `n ≠ 0`. For every homomorphism `Φ` on `Aut(K / F)` which is trivial on
the automorphisms acting trivially on `E[n]`, the squares of any two values of `Φ` commute. -/
theorem commute_map_sq (hW : W.HasGeometricCM) (hn : n ≠ 0) (Φ : (K ≃ₐ[F] K) →* M)
    (hΦ : (W.torsionGaloisRepresentation K n).ker ≤ Φ.ker) (σ τ : K ≃ₐ[F] K) :
    Commute (Φ σ ^ 2) (Φ τ ^ 2) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨f, hf⟩ := hW.exists_notMem_range_intCast K
  -- the squares of automorphisms fix every endomorphism, so they commute on `E[n]`
  rw [← map_pow, ← map_pow, ← MonoidHom.commutatorElement_mem_ker_iff]
  exact hΦ <| (MonoidHom.commutatorElement_mem_ker_iff _).mpr <|
    commute_torsionGaloisRepresentation_of_mem_ker (Nat.cast_ne_zero.mpr hn) hf
      (Hom.sq_mem_ker_galoisAction W σ) (Hom.sq_mem_ker_galoisAction W τ)

/-- **Elements of odd order in the Galois image of a curve with complex multiplication commute**:
in the situation of `WeierstrassCurve.HasGeometricCM.commute_map_sq`, two values of `Φ` of odd order
commute. -/
theorem commute_map_of_odd_orderOf (hW : W.HasGeometricCM) (hn : n ≠ 0) (Φ : (K ≃ₐ[F] K) →* M)
    (hΦ : (W.torsionGaloisRepresentation K n).ker ≤ Φ.ker) {σ τ : K ≃ₐ[F] K}
    (hσ : Odd (orderOf (Φ σ))) (hτ : Odd (orderOf (Φ τ))) : Commute (Φ σ) (Φ τ) := by
  -- an element of odd order is a power of its square
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime (Nat.coprime_two_left.mpr hσ)
  obtain ⟨l, hl⟩ := exists_pow_eq_self_of_coprime (Nat.coprime_two_left.mpr hτ)
  exact hk ▸ hl ▸ (hW.commute_map_sq hn Φ hΦ σ τ).pow_pow k l

end HasGeometricCM

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The matrices of `WeierstrassCurve.HasGeometricCM.commute_map_sq`, for a representation with a
finite basis. -/
private theorem HasGeometricCM.commute_toMatrix_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hW : W.HasGeometricCM) (hn : n ≠ 0) (ρ : Representation R (K ≃ₐ[F] K) V)
    (hρ : (W.torsionGaloisRepresentation K n).ker ≤ ρ.ker) (b : Module.Basis ι R V)
    (σ τ : K ≃ₐ[F] K) :
    Commute (LinearMap.toMatrix b b (ρ σ) ^ 2) (LinearMap.toMatrix b b (ρ τ) ^ 2) := by
  rw [LinearMap.toMatrix_pow, LinearMap.toMatrix_pow, commute_iff_eq, ← LinearMap.toMatrix_mul,
    ← LinearMap.toMatrix_mul, (hW.commute_map_sq hn ρ hρ σ τ).eq]

/-- **Two opposite transvections in the Galois image exclude complex multiplication.** Let `W` be an
elliptic curve over a field `F` of characteristic zero, `K` a separably closed extension of `F`,
`n ≠ 0`, and `ρ` a representation of `Aut(K / F)` with a finite basis `b`, on which the
automorphisms acting trivially on `E[n]` act trivially, such as `E[n]` itself or its dual. If two
automorphisms act by the matrices `1 + x E_ij` and `1 + y E_ji`, with `i ≠ j` and `4 x y ≠ 0`, then
`W` has no geometric complex multiplication. The condition `4 x y ≠ 0` cannot be omitted: for
`n = 2`, the Galois group of `ℚ` acts on the `2`-torsion of `y² = x³ - 2`, which has complex
multiplication by `ℤ[ζ₃]`, through all of `GL₂(𝔽₂)`. -/
theorem not_hasGeometricCM_of_toMatrix_eq_transvection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hn : n ≠ 0) (ρ : Representation R (K ≃ₐ[F] K) V)
    (hρ : (W.torsionGaloisRepresentation K n).ker ≤ ρ.ker) (b : Module.Basis ι R V) {i j : ι}
    (hij : i ≠ j) {x y : R} (hxy : 4 * (x * y) ≠ 0) {σ τ : K ≃ₐ[F] K}
    (hσ : LinearMap.toMatrix b b (ρ σ) = Matrix.transvection i j x)
    (hτ : LinearMap.toMatrix b b (ρ τ) = Matrix.transvection j i y) :
    ¬ W.HasGeometricCM := fun hW ↦ hxy <| by
  have h := hW.commute_toMatrix_sq hn ρ hρ b σ τ
  rw [hσ, hτ, Matrix.transvection_pow hij, Matrix.transvection_pow hij.symm,
    Matrix.commute_transvection_transvection_iff hij] at h
  linear_combination h

/-- **An image containing `SL₂` excludes complex multiplication.** Let `W` be an elliptic curve over
a field `F` of characteristic zero, `K` a separably closed extension of `F`, `n ≠ 0`, and `ρ` a
representation of `Aut(K / F)` over a ring `R` in which `2 ≠ 0`, with a basis `b` of two vectors, on
which the automorphisms acting trivially on `E[n]` act trivially, such as `E[n]` itself when
`n ≥ 3`. If every matrix in `SL₂(R)` is the matrix of some automorphism, then `W` has no
geometric complex multiplication. -/
theorem not_hasGeometricCM_of_forall_exists_toMatrix_eq (hn : n ≠ 0)
    (ρ : Representation R (K ≃ₐ[F] K) V)
    (hρ : (W.torsionGaloisRepresentation K n).ker ≤ ρ.ker) (b : Module.Basis (Fin 2) R V)
    (h2 : (2 : R) ≠ 0)
    (h : ∀ g : Matrix.SpecialLinearGroup (Fin 2) R, ∃ σ : K ≃ₐ[F] K,
      LinearMap.toMatrix b b (ρ σ) = g) :
    ¬ W.HasGeometricCM := fun hW ↦ h2 <| by
  -- the squares of `[[1, 1], [0, 1]]` and of `[[0, -1], [1, -1]]`, of order three, do not commute
  obtain ⟨σ, hσ⟩ := h ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  obtain ⟨τ, hτ⟩ := h ⟨!![0, -1; 1, -1], by simp [Matrix.det_fin_two]⟩
  have hcomm := (hW.commute_toMatrix_sq hn ρ hρ b σ τ).eq
  rw [hσ, hτ] at hcomm
  have h00 := congrFun (congrFun hcomm 0) 0
  simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00
  linear_combination -h00

end CharZero

end WeierstrassCurve
