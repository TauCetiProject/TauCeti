/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.GaloisSymbol.Functoriality
public import TauCeti.RingTheory.MilnorK.Transfer.Finite
import TauCeti.FieldTheory.GaloisCohomology.Corestriction.GaloisSymbol
import TauCeti.FieldTheory.GaloisCohomology.Kummer.AlgebraicExtension
import TauCeti.FieldTheory.IntermediateField.Adjoin.PrimitiveElement
import TauCeti.FieldTheory.PrimeToClosure
import TauCeti.FieldTheory.Separable.PrimeDegree
import TauCeti.RingTheory.Artinian.Finite

/-!
# The Galois symbol of a transfer

Let `L/K` be a finite extension of fields, `n` a natural number invertible in `K`, and `h_K`, `h_L`
the Galois symbols `K_hᴹ → Hʰ(-, μₙ^{⊗h})` of `K` and `L`. This file proves that if `z ∈ K_hᴹ(L)`
has Galois symbol the image of a class `y ∈ Hʰ(G_K, μₙ^{⊗h})`, then its Milnor norm
`N z ∈ K_hᴹ(K)` (`TauCeti.MilnorK.transfer`) satisfies

```text
h_K (N z) = [L : K] • y        (when h_L z = res_{L/K} y).
```

The extension need not be separable or normal. When `L/K` is separable this is the case of
`h_K ∘ N = cor ∘ h_L` for classes whose Galois symbol comes from `K`, since
`cor (res y) = [L : K] • y`. The compatibility of the Galois symbol with corestriction is not proved
here for all classes over `L`.

The proof first treats a field `F` whose finite extensions all have degree a power of a prime `p`
invertible in `F`. Such an extension is a tower of extensions of degree `p`, along which the Galois
symbol is compatible with transfer and corestriction on all classes
(`TauCeti.galoisSymbol_simpleTransfer_of_finrank_eq`). For a general field `K`, both sides of the
formula agree over every such field `F` algebraic over `K`, by the base change formula for the
transfer. Taking for `F` a prime-to-`p` closure of `K`, their difference is killed by a number prime
to `p`. This holds for every prime divisor `p` of `n`, and for `h ≥ 1` the difference is also killed
by `n`, so it is zero.

## Main results

* `TauCeti.galoisSymbol_transfer_eq_finrank_nsmul`: `h_K (N z) = [L : K] • y` if
  `h_L z = res_{L/K} y`.

## References

* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge University Press
  (2006), §7.3 for the reduction to fields whose finite extensions have `p`-power degree, and §7.5,
  Proposition 7.5.5, for the compatibility of the Galois symbol with corestriction.
* H. Bass, J. Tate, *The Milnor ring of a global field*, Algebraic K-theory II, Lecture Notes in
  Mathematics 342, Springer (1973), Chapter I, §5, for the transfer.
-/

public section

open IntermediateField Module
open scoped TensorProduct

universe u

namespace TauCeti

open ContCohomology DiagonalTensorPower

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {n h : ℕ}

local notation "μ⊗[" K ", " n ", " h "]" =>
  ofDiscreteModule ℤ (AbsoluteGaloisGroup K)
    (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h)

/-- The formula `h_K (N z) = [L : K] • y` for a trivial extension `L/K`. -/
private theorem galoisSymbol_transfer_of_finrank_eq_one (hn : IsUnit (n : K)) (h1 : finrank K L = 1)
    {y : continuousCohomology.{0, u, u} h μ⊗[K, n, h]} {z : MilnorK.degree L h}
    (hz : galoisSymbol (K := L) (n := n) (by simpa using hn.map (algebraMap K L)) h z =
      kummerTensorBaseChange K L n h h y) :
    galoisSymbol hn h (MilnorK.transfer K L h z) = finrank K L • y := by
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  -- both sides agree over `L`, so their difference is killed by `[L : K] = 1`
  have h0 := finrank_nsmul_eq_zero_of_kummerTensorBaseChange_eq_zero (L := L)
    (x := galoisSymbol hn h (MilnorK.transfer K L h z) - y) (by
      rw [map_sub, kummerTensorBaseChange_galoisSymbol hn L,
        MilnorK.degreeMap_algebraMap_transfer_of_surjective
          (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h1).surjective, hz, sub_self])
  rw [h1, one_smul, sub_eq_zero] at h0
  rw [h0, h1, one_smul]

/-- The formula `h_F (N z) = [E : F] • y` when all finite extensions of `F` have `p`-power
degree. -/
private theorem galoisSymbol_transfer_of_forall_finrank_eq_pow {F E : Type u} [Field F]
    [Field E] [Algebra F E] [FiniteDimensional F E] {p : ℕ}
    (hF : ∀ (M : Type u) [Field M] [Algebra F M] [FiniteDimensional F M], ∃ k, finrank F M = p ^ k)
    (hp : IsUnit (p : F)) (hn : IsUnit (n : F))
    {y : continuousCohomology.{0, u, u} h μ⊗[F, n, h]} {z : MilnorK.degree E h}
    (hz : galoisSymbol (K := E) (n := n) (by simpa using hn.map (algebraMap F E)) h z =
      kummerTensorBaseChange F E n h h y) :
    galoisSymbol hn h (MilnorK.transfer F E h z) = finrank F E • y := by
  induction hd : finrank F E using Nat.strong_induction_on generalizing F with | _ d ih =>
  by_cases h1 : finrank F E = 1
  · exact hd ▸ galoisSymbol_transfer_of_finrank_eq_one hn h1 hz
  -- `E` contains an extension `F⟮α⟯` of `F` of degree `p`
  have hpoly (f : Polynomial F) (hf : Irreducible f) : ∃ k, f.natDegree = p ^ k :=
    exists_natDegree_eq_pow_of_forall_finrank_eq_pow hF hf
  obtain ⟨M, -, hM⟩ := exists_normal_finrank_eq_of_forall_finrank_eq_pow hF h1
  obtain ⟨a, ha⟩ :=
    Field.exists_adjoin_simple_eq_top_of_finrank_eq_of_irreducible_natDegree_pow hpoly hM
  let α : E := a
  have hαp : finrank F F⟮α⟯ = p := by rw [← lift_adjoin_simple, ha, lift_top, hM]
  have hmul := finrank_mul_finrank F F⟮α⟯ E
  have hlt : finrank F⟮α⟯ E < d := by
    rw [← hd, ← hmul, hαp]
    exact lt_mul_left finrank_pos (prime_of_forall_finrank_eq_pow hF h1).one_lt
  have IH := ih _ hlt (exists_finrank_eq_pow_of_forall_finrank_eq_pow hF)
    (by simpa using hp.map (algebraMap F F⟮α⟯)) (by simpa using hn.map (algebraMap F F⟮α⟯))
    (y := kummerTensorBaseChange F F⟮α⟯ n h h y) (by rw [hz, kummerTensorBaseChange_comp_apply]) rfl
  have : Algebra.IsSeparable F F⟮α⟯ :=
    Algebra.isSeparable_of_cast_finrank_ne_zero (by rw [hαp]; exact hp.ne_zero)
  have hcor : galoisSymbol hn h (MilnorK.transfer F E h z) =
      finrank F⟮α⟯ E • finrank F F⟮α⟯ • y := by
    rw [← MilnorK.transfer_transfer (K := F⟮α⟯), MilnorK.transfer_adjoin_simple (.of_finite F α),
      galoisSymbol_simpleTransfer_of_finrank_eq F n hpoly _ IsSepClosed.lift hn hαp, IH, map_nsmul,
      kummerTensorCor_kummerTensorBaseChange]
  rw [hcor, smul_smul, mul_comm, hmul, hd]

/-- **The degree of a finite extension after base change**: for a finite extension `L/K` and an
arbitrary extension `F/K`, the degree `[L : K]` is the sum of `e(P) [κ(P) : F]` over the primes `P`
of `F ⊗[K] L`, where `e(P)` is the length of the local ring at `P`. -/
private theorem finsum_length_mul_finrank_residueField [FiniteDimensional K L] (F : Type u)
    [Field F] [Algebra K F] :
    ∑ᶠ P : PrimeSpectrum (F ⊗[K] L),
      (Module.length (Localization.AtPrime P.asIdeal) (Localization.AtPrime P.asIdeal)).toNat *
        finrank F P.asIdeal.ResidueField = finrank K L := by
  let := Algebra.TensorProduct.rightAlgebra (R := K) (A := F) (B := L)
  have : IsArtinianRing (F ⊗[K] L) := .of_isPushout K F L _
  -- this is the base change formula for the transfer in degree zero, where `K_0ᴹ = ℤ`
  have H := MilnorK.degreeMap_algebraMap_transfer_eq_finsum (F := K) (F' := F) (F ⊗[K] L)
    (MilnorK.degreeZeroEquiv 1 : MilnorK.degree L 0)
  have := Fintype.ofFinite (PrimeSpectrum (F ⊗[K] L))
  rw [finsum_eq_sum_of_fintype] at H ⊢
  simp only [MilnorK.transfer_degreeZeroEquiv, MilnorK.degreeMap_degreeZeroEquiv, mul_one,
    ← map_nsmul, ← map_sum, EmbeddingLike.apply_eq_iff_eq] at H
  simp only [nsmul_eq_mul] at H
  exact_mod_cast H.symm

/-- The formula `h_K (N z) = [L : K] • y` holds over every extension `F` of `K` all of whose finite
extensions have `p`-power degree. -/
private theorem kummerTensorBaseChange_galoisSymbol_transfer [FiniteDimensional K L]
    (hn : IsUnit (n : K)) {F : Type u} [Field F] [Algebra K F] {p : ℕ}
    (hF : ∀ (M : Type u) [Field M] [Algebra F M] [FiniteDimensional F M], ∃ k, finrank F M = p ^ k)
    (hp : IsUnit (p : F))
    {y : continuousCohomology.{0, u, u} h μ⊗[K, n, h]} {z : MilnorK.degree L h}
    (hz : galoisSymbol (K := L) (n := n) (by simpa using hn.map (algebraMap K L)) h z =
      kummerTensorBaseChange K L n h h y) :
    kummerTensorBaseChange K F n h h (galoisSymbol hn h (MilnorK.transfer K L h z)) =
      finrank K L • kummerTensorBaseChange K F n h h y := by
  let := Algebra.TensorProduct.rightAlgebra (R := K) (A := F) (B := L)
  have : IsArtinianRing (F ⊗[K] L) := .of_isPushout K F L _
  have := Fintype.ofFinite (PrimeSpectrum (F ⊗[K] L))
  rw [kummerTensorBaseChange_galoisSymbol hn F,
    MilnorK.degreeMap_algebraMap_transfer_eq_finsum (F ⊗[K] L),
    ← finsum_length_mul_finrank_residueField (K := K) (L := L) F, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have : FiniteDimensional F P.asIdeal.ResidueField := .residueField_of_isPushout K F L _
  rw [map_nsmul, mul_smul]
  congr 1
  refine galoisSymbol_transfer_of_forall_finrank_eq_pow hF hp _ ?_
  rw [kummerTensorBaseChange_comp_apply]
  exact galoisSymbol_degreeMap_of_comp_algebraMap_eq hn _
    (IsScalarTower.algebraMap_eq K L _).symm hz

/-- **The Galois symbol of a transfer.** Let `L/K` be an extension and let `z ∈ K_hᴹ(L)` have Galois
symbol the image of a class `y ∈ Hʰ(G_K, μₙ^{⊗h})`. Then the Galois symbol of the Milnor norm of `z`
is `[L : K] • y`. If `L/K` is infinite, both sides are zero by definition. -/
theorem galoisSymbol_transfer_eq_finrank_nsmul (hn : IsUnit (n : K))
    {y : continuousCohomology.{0, u, u} h μ⊗[K, n, h]} {z : MilnorK.degree L h}
    (hz : galoisSymbol (K := L) (n := n) (by simpa using hn.map (algebraMap K L)) h z =
      kummerTensorBaseChange K L n h h y) :
    galoisSymbol hn h (MilnorK.transfer K L h z) = finrank K L • y := by
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  by_cases hfin : FiniteDimensional K L
  swap
  · rw [MilnorK.transfer_of_not_finiteDimensional hfin, finrank_of_not_finite hfin, zero_smul,
      LinearMap.zero_apply, map_zero]
  obtain rfl | hh := eq_or_ne h 0
  · -- in degree zero every class over `L` comes from `K`
    obtain ⟨m, rfl⟩ := MilnorK.degreeZeroEquiv.surjective z
    rw [← MilnorK.degreeMap_degreeZeroEquiv (algebraMap K L)] at hz ⊢
    rw [← kummerTensorBaseChange_galoisSymbol hn L] at hz
    rw [MilnorK.transfer_degreeMap_algebraMap, map_nsmul, ← sub_eq_zero, ← smul_sub]
    exact finrank_nsmul_eq_zero_of_kummerTensorBaseChange_eq_zero (L := L)
      (by rw [map_sub, hz, sub_self])
  rw [← sub_eq_zero]
  set w := galoisSymbol hn h (MilnorK.transfer K L h z) - finrank K L • y with hw
  have hnw : addOrderOf w ∣ n := addOrderOf_dvd_of_nsmul_eq_zero (nsmul_kummerTensor_eq_zero hh h w)
  by_contra hw0
  -- otherwise some prime `p` divides the order of `w`, which divides `n`
  obtain ⟨p, hp, hpw⟩ := Nat.exists_prime_and_dvd (mt AddMonoid.addOrderOf_eq_one_iff.1 hw0)
  obtain ⟨F, hF⟩ := exists_maximal_isPExtension {p}ᶜ K (AlgebraicClosure K)
  have : Algebra.IsAlgebraic K F := hF.prop.isAlgebraic
  have hpF : IsUnit (p : F) := by
    simpa using (isUnit_of_dvd_unit (Nat.cast_dvd_cast (hpw.trans hnw)) hn).map (algebraMap K F)
  have hwF : kummerTensorBaseChange K F n h h w = 0 := by
    rw [hw, map_sub, map_nsmul, kummerTensorBaseChange_galoisSymbol_transfer hn
      (fun M _ _ _ ↦ exists_finrank_eq_pow_of_maximal_isPExtension_of_isAlgClosure hF M) hpF hz,
      sub_self]
  -- so `w` dies in an extension of degree prime to `p`, and is killed by that degree
  obtain ⟨E, _, -, hE⟩ := exists_finiteDimensional_kummerTensorBaseChange_eq_zero hwF
  exact ((isPNumber_compl_singleton_iff hp).1 (hF.prop.isPNumber_finrank E)).2 <| hpw.trans <|
    addOrderOf_dvd_of_nsmul_eq_zero (finrank_nsmul_eq_zero_of_kummerTensorBaseChange_eq_zero hE)

end TauCeti
