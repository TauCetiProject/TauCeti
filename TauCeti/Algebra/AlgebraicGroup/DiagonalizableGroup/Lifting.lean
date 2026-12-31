/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Noetherian.Nilpotent
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Lifting
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
import TauCeti.Algebra.Coalgebra.Convolution.BaseChange
import TauCeti.Algebra.Coalgebra.Convolution.OrthogonalIdempotents
import TauCeti.Algebra.Coalgebra.MonoidAlgebra
import TauCeti.Algebra.HopfAlgebra.Cointegral.MonoidAlgebra
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Lifting homomorphisms from a diagonalizable group

Let `R → S` be a surjective homomorphism of commutative rings with kernel `I`, let `G = Spec H` be a
smooth affine group over `R`, and let `D(M) = Spec R[M]` for a commutative monoid `M`; if `M` is a
group, this is the diagonalizable group with character group `M`. This file proves that every
homomorphism `D(M) → G` over `S` lifts to a homomorphism over `R` in two cases: when `I` is
nilpotent, and when `R` is `I`-adically complete with finitely many minimal primes and a nilpotent
nilradical, for example a complete Noetherian ring or integral domain. For `M = ℤ` this says that
every cocharacter of the special fibre of a smooth affine group over a complete discrete valuation
ring lifts to a cocharacter of the group.

The nilpotent case holds because `D(M)` has a normalized invariant integral, the coefficient of `1`
in `R[M]`. In the complete case, the nilpotent case gives compatible homomorphisms over all the
quotients `R / I ^ (n + 1)`. The coefficients of `m : M` in these homomorphisms converge to a linear
form `e m` on `H`, and these forms are orthogonal idempotents for the convolution product. To obtain
a map `H → R[M]` from them, one has to know that for each `h` only finitely many `e m h` are
nonzero. Over a ring as above this is true for every family of orthogonal idempotents
(`OrthogonalIdempotents.finite_setOfPred_apply_ne_zero_of_finite_minimalPrimes`), and so no
finiteness assumption on `H` is needed.

## Main results

* `BialgHom.exists_monoidAlgebraBaseChange_eq_of_isNilpotent_ker` and
  `BialgHom.exists_monoidAlgebraBaseChange_eq_of_isAdicComplete_ker`: homomorphisms from a
  diagonalizable group lift along a nilpotent ideal, and from `R / I` to a Noetherian `I`-adically
  complete ring `R`.
* `BialgHom.exists_monoidAlgebraBaseChange_eq_of_isAdicComplete_ker_of_finite_minimalPrimes`: the
  complete case for a ring with finitely many minimal primes and a nilpotent nilradical.
* `BialgHom.exists_baseChangeCocharacter_eq_of_isNilpotent_ker` and
  `BialgHom.exists_baseChangeCocharacter_eq_of_isAdicComplete_ker`, with
  `BialgHom.exists_baseChangeCocharacter_eq_of_isAdicComplete_ker_of_finite_minimalPrimes`: the same
  for cocharacters.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé IX, Théorèmes 3.6 and 7.1.
-/

public section

open Coalgebra TauCeti TensorProduct WithConv

namespace BialgHom

variable {R H M : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommMonoid M]

/-- **Homomorphisms from a diagonalizable group lift along nilpotent ideals.** Let `G = Spec H` be a
formally smooth affine group over `R`, and let `R → S` be surjective with nilpotent kernel. Every
homomorphism `D(M) → G` over `S` is the base change of a homomorphism over `R`. -/
theorem exists_monoidAlgebraBaseChange_eq_of_isNilpotent_ker [Algebra.FormallySmooth R H]
    {S : Type*} [CommRing S] [Algebra R S] (hS : Function.Surjective (algebraMap R S))
    (hker : IsNilpotent (RingHom.ker (algebraMap R S)))
    (g₀ : S ⊗[R] H →ₐc[S] MonoidAlgebra S M) :
    ∃ g : H →ₐc[R] MonoidAlgebra R M, g.monoidAlgebraBaseChange S = g₀ := by
  obtain ⟨g, hg⟩ := exists_map_id_eq_of_isNilpotent_ker
    (LinearMap.isLeftInvariantIntegral_iff_isLeftCointegral.mpr
      TauCeti.isLeftCointegral_monoidAlgebra_coord_one)
    (by simp [MonoidAlgebra.one_def, ← MonoidAlgebra.basis_apply]) hS hker
    ((MonoidAlgebra.scalarTensorBialgEquiv R S (G := M)).symm.toBialgHom.comp g₀)
  refine ⟨g, ?_⟩
  rw [monoidAlgebraBaseChange_def, hg]
  ext x : 1
  simp

section Complete

variable {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- Lifting along a surjection of `R`-algebras with nilpotent kernel, on coefficients. -/
private theorem exists_mapAlgHom_eq [Algebra.FormallySmooth R H] (ψ : A →ₐ[R] B)
    (hψ : Function.Surjective ψ) (hker : IsNilpotent (RingHom.ker (ψ : A →+* B)))
    (g₀ : B ⊗[R] H →ₐc[B] MonoidAlgebra B M) :
    ∃ g : A ⊗[R] H →ₐc[A] MonoidAlgebra A M,
      ∀ h m, ψ ((g (1 ⊗ₜ h)).coeff m) = (g₀ (1 ⊗ₜ h)).coeff m := by
  let _ : Algebra A B := ψ.toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq fun x ↦ (ψ.commutes x).symm
  let γ := g₀.comp (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R A H B).toBialgHom
  obtain ⟨g, hg⟩ := exists_monoidAlgebraBaseChange_eq_of_isNilpotent_ker (R := A) (H := A ⊗[R] H)
    (S := B) hψ hker γ
  refine ⟨g, fun h m ↦ ?_⟩
  have h₁ := congrArg (fun z ↦ z.coeff m) (DFunLike.congr_fun hg (1 ⊗ₜ (1 ⊗ₜ h)))
  -- The algebra structure on `B` is defined by `ψ`.
  have h₂ (a : A) : algebraMap A B a = ψ a := rfl
  simpa [γ, h₂] using h₁

/-- The coefficient of `m` in `g (1 ⊗ h)`, as a linear form in `h`. -/
private noncomputable def coeffForm (g : A ⊗[R] H →ₐc[A] MonoidAlgebra A M) (m : M) :
    WithConv (H →ₗ[R] A) :=
  toConv ((Comodule.monoidCoeff A M m ∘ₗ g.toLinearMap).restrictScalars R ∘ₗ
    TensorProduct.mk R A H 1)

private theorem coeffForm_apply (g : A ⊗[R] H →ₐc[A] MonoidAlgebra A M) (m : M) (h : H) :
    coeffForm g m h = (g (1 ⊗ₜ h)).coeff m :=
  Comodule.monoidCoeff_apply A M m _

private theorem convPrecomp_monoidCoeff_one_tmul (g : A ⊗[R] H →ₐc[A] MonoidAlgebra A M) (m : M)
    (h : H) : g.toCoalgHom.convPrecomp (toConv (Comodule.monoidCoeff A M m)) (1 ⊗ₜ h) =
      coeffForm g m h := by
  simp [CoalgHom.convPrecomp_apply_ofConv, coeffForm_apply]

/-- The coefficient forms of a homomorphism are orthogonal idempotents. -/
private theorem coeffForm_mul_coeffForm [DecidableEq M] (g : A ⊗[R] H →ₐc[A] MonoidAlgebra A M)
    (m n : M) (h : H) :
    (coeffForm g m * coeffForm g n) h = if m = n then coeffForm g m h else 0 := by
  have he := TauCeti.DiagonalizableGroup.orthogonalIdempotents_convPrecomp_monoidCoeff
    (X := M) (g.toCoalgHom)
  have h₁ := LinearMap.map_convMul_apply_one_tmul (RingHom.id A) (G₁ := coeffForm g m)
    (G₂ := coeffForm g n) (F₁ := g.toCoalgHom.convPrecomp (toConv (Comodule.monoidCoeff A M m)))
    (F₂ := g.toCoalgHom.convPrecomp (toConv (Comodule.monoidCoeff A M n)))
    (convPrecomp_monoidCoeff_one_tmul g m) (convPrecomp_monoidCoeff_one_tmul g n) h
  rw [← h₁, he.mul_eq m n]
  split_ifs
  · exact convPrecomp_monoidCoeff_one_tmul g m h
  · simp

section Limit

variable {I : Ideal R}

/-- Let `R` be `I`-adically separated. A linear map `F : H → R[M]` whose coefficient forms are
orthogonal idempotents and which is a homomorphism modulo every power of `I` is a homomorphism. -/
private theorem exists_eq_of_forall_mapAlgHom_eq [IsHausdorff I R]
    (g : ∀ n, (R ⧸ I ^ (n + 1)) ⊗[R] H →ₐc[R ⧸ I ^ (n + 1)] MonoidAlgebra (R ⧸ I ^ (n + 1)) M)
    (F : H →ₗ[R] MonoidAlgebra R M)
    (hF : ∀ n h, MonoidAlgebra.mapAlgHom M (Ideal.Quotient.mkₐ R (I ^ (n + 1))) (F h) =
      g n (1 ⊗ₜ h))
    (he : OrthogonalIdempotents fun m ↦ toConv (Comodule.monoidCoeff R M m ∘ₗ F)) :
    ∃ f : H →ₐc[R] MonoidAlgebra R M, ∀ h, f h = F h := by
  classical
  have hext {x y : MonoidAlgebra R M}
      (h : ∀ n, MonoidAlgebra.mapAlgHom M (Ideal.Quotient.mkₐ R (I ^ (n + 1))) x =
        MonoidAlgebra.mapAlgHom M (Ideal.Quotient.mkₐ R (I ^ (n + 1))) y) : x = y :=
    MonoidAlgebra.ext (DFunLike.coe_injective (IsHausdorff.StrictMono.funext' I
      (strictMono_id.add_const 1) fun n m ↦ by simpa using congrArg (fun z ↦ z.coeff m) (h n)))
  let f : H →ₐ[R] MonoidAlgebra R M := .ofLinearMap F
    (hext fun n ↦ by rw [hF, map_one, ← Algebra.TensorProduct.one_def, map_one])
    fun x y ↦ hext fun n ↦ by
      rw [hF, map_mul, hF, hF, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hcoeff (z : H ⊗[R] H) (m n : M) :
      (MonoidAlgebra.tensorEquiv R (Algebra.TensorProduct.map f f z)).coeff (m, n) =
        LinearMap.mul' R R (TensorProduct.map (Comodule.monoidCoeff R M m ∘ₗ F)
          (Comodule.monoidCoeff R M n ∘ₗ F) z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, MonoidAlgebra.coeff_add, add_apply, hx, hy]
    | tmul x y => simp [f]
  have hcomul (h : H) : Algebra.TensorProduct.map f f (comul (R := R) h) = comul (F h) := by
    refine (MonoidAlgebra.tensorEquiv R).injective (MonoidAlgebra.ext (Finsupp.ext fun ⟨m, n⟩ ↦ ?_))
    have h₁ := congr(($(he.mul_eq m n)).ofConv h)
    rw [LinearMap.convMul_apply, ofConv_toConv, ofConv_toConv] at h₁
    rw [hcoeff, MonoidAlgebra.tensorEquiv_comul_apply, h₁]
    split_ifs <;> simp
  have hf : (Algebra.TensorProduct.map f f).comp (Bialgebra.comulAlgHom R H) =
      (Bialgebra.comulAlgHom R (MonoidAlgebra R M)).comp f := AlgHom.ext hcomul
  exact ⟨.ofAlgHom f (f.counitAlgHom_comp_of_map_comp_comulAlgHom hf) hf, fun h ↦ rfl⟩

/-- The successive lifts of a homomorphism over `S` to the quotients `R / I ^ (n + 1)`, where `I`
is the kernel of `R → S`. -/
private theorem exists_seq_lift [Algebra.FormallySmooth R H] {S : Type*} [CommRing S] [Algebra R S]
    (hS : Function.Surjective (algebraMap R S)) (hI : RingHom.ker (algebraMap R S) = I)
    (g₀ : S ⊗[R] H →ₐc[S] MonoidAlgebra S M) :
    ∃ g : ∀ n, (R ⧸ I ^ (n + 1)) ⊗[R] H →ₐc[R ⧸ I ^ (n + 1)] MonoidAlgebra (R ⧸ I ^ (n + 1)) M,
      (∀ n h m, Ideal.Quotient.factorPow I (n + 1).le_succ ((g (n + 1) (1 ⊗ₜ h)).coeff m) =
        (g n (1 ⊗ₜ h)).coeff m) ∧
      ∀ (r : R) h m, Ideal.Quotient.mk (I ^ (0 + 1)) r = (g 0 (1 ⊗ₜ h)).coeff m →
        algebraMap R S r = (g₀ (1 ⊗ₜ h)).coeff m := by
  have hle : I ^ (0 + 1) ≤ RingHom.ker (algebraMap R S) := by
    rw [zero_add, pow_one, hI]
  let ψ : R ⧸ I ^ (0 + 1) →ₐ[R] S := Ideal.Quotient.liftₐ _ (Algebra.ofId R S) fun _ h ↦ hle h
  have hψ (r : R) : ψ (Ideal.Quotient.mk _ r) = algebraMap R S r :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp _ (Algebra.ofId R S) fun _ h ↦ hle h) r
  have hker : IsNilpotent (RingHom.ker (ψ : R ⧸ I ^ (0 + 1) →+* S)) :=
    ⟨1, Ideal.ker_liftₐ_pow_eq_bot _ (by rw [zero_add, ← hI]; exact le_rfl)⟩
  obtain ⟨g₁, hg₁⟩ := exists_mapAlgHom_eq ψ
    (fun s ↦ (hS s).imp' (Ideal.Quotient.mk _) fun r hr ↦ (hψ r).trans hr) hker g₀
  have hstep (n : ℕ) (g : (R ⧸ I ^ (n + 1)) ⊗[R] H →ₐc[R ⧸ I ^ (n + 1)]
      MonoidAlgebra (R ⧸ I ^ (n + 1)) M) :=
    exists_mapAlgHom_eq (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (I := I) (n + 1).le_succ))
      (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (n + 1).le_succ))
      ⟨2, by
        rw [Ideal.Quotient.coe_factorₐ, Ideal.Quotient.factor_ker, ← Ideal.map_pow, ← pow_mul]
        exact Ideal.map_mk_eq_bot_of_le (Ideal.pow_le_pow_right (by lia))⟩ g
  choose next hnext using hstep
  let g (n : ℕ) : (R ⧸ I ^ (n + 1)) ⊗[R] H →ₐc[R ⧸ I ^ (n + 1)] MonoidAlgebra (R ⧸ I ^ (n + 1)) M :=
    n.rec g₁ next
  -- By the recursion, `g (n + 1)` is `next n (g n)`.
  refine ⟨g, fun n h m ↦ (Ideal.Quotient.factorₐ_apply ..).symm.trans (hnext n (g n) h m),
    fun r h m hr ↦ ?_⟩
  rw [← hψ, hr]
  exact hg₁ h m

/-- The limit of compatible coefficient forms. -/
private theorem exists_orthogonalIdempotents [IsAdicComplete I R]
    (g : ∀ n, (R ⧸ I ^ (n + 1)) ⊗[R] H →ₐc[R ⧸ I ^ (n + 1)] MonoidAlgebra (R ⧸ I ^ (n + 1)) M)
    (hg : ∀ n h m, Ideal.Quotient.factorPow I (n + 1).le_succ ((g (n + 1) (1 ⊗ₜ h)).coeff m) =
        (g n (1 ⊗ₜ h)).coeff m) :
    ∃ e : M → WithConv (H →ₗ[R] R), OrthogonalIdempotents e ∧
      ∀ n h m, Ideal.Quotient.mk (I ^ (n + 1)) (e m h) = (g n (1 ⊗ₜ h)).coeff m := by
  classical
  choose a ha using fun m ↦ IsAdicComplete.exists_linearMap_mk_eq
    (strictMono_id.add_const 1) (fun n ↦ (coeffForm (g n) m).ofConv) fun n h ↦ by
      rw [coeffForm_apply, coeffForm_apply, hg]
  have hmul (m m' : M) : toConv (a m) * toConv (a m') = if m = m' then toConv (a m) else 0 := by
    refine WithConv.ofConv_injective (LinearMap.coe_injective (IsHausdorff.StrictMono.funext' I
      (strictMono_id.add_const 1) fun n h ↦ ?_))
    have h₁ (m : M) : (Ideal.Quotient.mkₐ R (I ^ (n + 1))).toLinearMap ∘ₗ a m =
        (coeffForm (g n) m).ofConv := LinearMap.ext fun h ↦ ha m n h
    have h₂ := LinearMap.congr_fun (LinearMap.algHom_comp_convMul_distrib
      (Ideal.Quotient.mkₐ R (I ^ (n + 1))) (toConv (a m)) (toConv (a m'))) h
    rw [ofConv_toConv, ofConv_toConv, h₁, h₁] at h₂
    refine h₂.trans ((coeffForm_mul_coeffForm (g n) m m' h).trans ?_)
    split_ifs
    · exact (ha m n h).symm
    · simp
  exact ⟨fun m ↦ toConv (a m), OrthogonalIdempotents.iff_mul_eq.mpr hmul,
    fun n h m ↦ (ha m n h).trans (coeffForm_apply _ _ _)⟩

end Limit

/-- **Homomorphisms from a diagonalizable group lift to a complete ring.** Let `R` be a ring with
finitely many minimal primes and a nilpotent nilradical, for example an integral domain. Let
`G = Spec H` be a formally smooth affine group over `R`, and let `R → S` be surjective such that `R`
is adically complete for the kernel. Every homomorphism `D(M) → G` over `S` is the base change of a
homomorphism over `R`. -/
theorem exists_monoidAlgebraBaseChange_eq_of_isAdicComplete_ker_of_finite_minimalPrimes
    (hfin : (minimalPrimes R).Finite) (hnil : IsNilpotent (nilradical R))
    [Algebra.FormallySmooth R H] {S : Type*} [CommRing S] [Algebra R S]
    (hS : Function.Surjective (algebraMap R S)) [IsAdicComplete (RingHom.ker (algebraMap R S)) R]
    (g₀ : S ⊗[R] H →ₐc[S] MonoidAlgebra S M) :
    ∃ g : H →ₐc[R] MonoidAlgebra R M, g.monoidAlgebraBaseChange S = g₀ := by
  obtain ⟨g, hg, hg₀⟩ := exists_seq_lift hS rfl g₀
  obtain ⟨e, he, heg⟩ := exists_orthogonalIdempotents g hg
  let c (h : H) : M →₀ R := .ofSupportFinite (fun m ↦ e m h)
    (he.finite_setOfPred_apply_ne_zero_of_finite_minimalPrimes hfin hnil h)
  have hc (h : H) (m : M) : c h m = e m h := congrFun Finsupp.ofSupportFinite_coe m
  let F : H →ₗ[R] MonoidAlgebra R M :=
    { toFun h := .ofCoeff (c h)
      map_add' x y := by ext m; simp [hc]
      map_smul' r x := by ext m; simp [hc] }
  have hF (h : H) (m : M) : (F h).coeff m = e m h := by simp [F, hc]
  have hFe : (fun m ↦ toConv (Comodule.monoidCoeff R M m ∘ₗ F)) = e :=
    funext fun m ↦ WithConv.ofConv_injective (LinearMap.ext fun h ↦
      (Comodule.monoidCoeff_apply R M m (F h)).trans (hF h m))
  obtain ⟨f, hf⟩ := exists_eq_of_forall_mapAlgHom_eq g F
    (fun n h ↦ by ext m; simpa [hF] using heg n h m) (hFe ▸ he)
  refine ⟨f, coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun h ↦ ?_))⟩
  ext m
  simpa [hf, hF] using hg₀ _ h m (heg 0 h m)

/-- **Homomorphisms from a diagonalizable group lift to a complete Noetherian ring.** Let
`G = Spec H` be a formally smooth affine group over a Noetherian ring `R`, and let `R → S` be
surjective such that `R` is adically complete for the kernel. Every homomorphism `D(M) → G` over `S`
is the base change of a homomorphism over `R`. -/
theorem exists_monoidAlgebraBaseChange_eq_of_isAdicComplete_ker [IsNoetherianRing R]
    [Algebra.FormallySmooth R H] {S : Type*} [CommRing S] [Algebra R S]
    (hS : Function.Surjective (algebraMap R S)) [IsAdicComplete (RingHom.ker (algebraMap R S)) R]
    (g₀ : S ⊗[R] H →ₐc[S] MonoidAlgebra S M) :
    ∃ g : H →ₐc[R] MonoidAlgebra R M, g.monoidAlgebraBaseChange S = g₀ :=
  exists_monoidAlgebraBaseChange_eq_of_isAdicComplete_ker_of_finite_minimalPrimes
    (minimalPrimes.finite_of_isNoetherianRing R) (IsNoetherianRing.isNilpotent_nilradical R) hS g₀

end Complete

section Cocharacter

variable {S : Type*} [CommRing S] [Algebra R S]

/-- Lifting a cocharacter is lifting the corresponding homomorphism from `D(ℤ)`. -/
private theorem exists_baseChangeCocharacter_eq_of_forall
    (h : ∀ g₀ : S ⊗[R] H →ₐc[S] MonoidAlgebra S (Multiplicative ℤ),
      ∃ g : H →ₐc[R] MonoidAlgebra R (Multiplicative ℤ), g.monoidAlgebraBaseChange S = g₀)
    (l₀ : S ⊗[R] H →ₐc[S] LaurentPolynomial S) :
    ∃ l : H →ₐc[R] LaurentPolynomial R, l.baseChangeCocharacter S = l₀ := by
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv S S ℤ
  let e' := AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ
  obtain ⟨g, hg⟩ := h (e.toBialgHom.comp l₀)
  refine ⟨e'.symm.toBialgHom.comp g,
    coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun h ↦ ?_))⟩
  refine e.injective (MonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_))
  have h₁ := congrArg (fun z ↦ z.coeff n) (DFunLike.congr_fun hg (1 ⊗ₜ h))
  refine (coeff_toMultiplicativeBialgEquiv_baseChangeCocharacter_one_tmul S _ h n).trans ?_
  simpa [e, e', Algebra.ofId_apply] using h₁

/-- **Cocharacters lift along nilpotent ideals.** If `R → S` is surjective with nilpotent kernel,
every cocharacter over `S` of a formally smooth affine group over `R` is the base change of a
cocharacter over `R`. -/
theorem exists_baseChangeCocharacter_eq_of_isNilpotent_ker [Algebra.FormallySmooth R H]
    (hS : Function.Surjective (algebraMap R S)) (hker : IsNilpotent (RingHom.ker (algebraMap R S)))
    (l₀ : S ⊗[R] H →ₐc[S] LaurentPolynomial S) :
    ∃ l : H →ₐc[R] LaurentPolynomial R, l.baseChangeCocharacter S = l₀ :=
  exists_baseChangeCocharacter_eq_of_forall
    (exists_monoidAlgebraBaseChange_eq_of_isNilpotent_ker hS hker) l₀

/-- **Cocharacters lift to a complete ring.** Let `R` be a ring with finitely many minimal primes
and a nilpotent nilradical, for example an integral domain, and let `R → S` be surjective such that
`R` is adically complete for the kernel. Every cocharacter over `S` of a formally smooth affine
group over `R` is the base change of a cocharacter over `R`. -/
theorem exists_baseChangeCocharacter_eq_of_isAdicComplete_ker_of_finite_minimalPrimes
    (hfin : (minimalPrimes R).Finite) (hnil : IsNilpotent (nilradical R))
    [Algebra.FormallySmooth R H] (hS : Function.Surjective (algebraMap R S))
    [IsAdicComplete (RingHom.ker (algebraMap R S)) R]
    (l₀ : S ⊗[R] H →ₐc[S] LaurentPolynomial S) :
    ∃ l : H →ₐc[R] LaurentPolynomial R, l.baseChangeCocharacter S = l₀ :=
  exists_baseChangeCocharacter_eq_of_forall
    (exists_monoidAlgebraBaseChange_eq_of_isAdicComplete_ker_of_finite_minimalPrimes hfin hnil hS)
    l₀

/-- **Cocharacters lift to a complete Noetherian ring.** Let `R` be a Noetherian ring and let
`R → S` be surjective such that `R` is adically complete for the kernel. Every cocharacter over `S`
of a formally smooth affine group over `R` is the base change of a cocharacter over `R`. In
particular, for a smooth affine group over a complete discrete valuation ring, every cocharacter of
the special fibre lifts. -/
theorem exists_baseChangeCocharacter_eq_of_isAdicComplete_ker [IsNoetherianRing R]
    [Algebra.FormallySmooth R H] (hS : Function.Surjective (algebraMap R S))
    [IsAdicComplete (RingHom.ker (algebraMap R S)) R]
    (l₀ : S ⊗[R] H →ₐc[S] LaurentPolynomial S) :
    ∃ l : H →ₐc[R] LaurentPolynomial R, l.baseChangeCocharacter S = l₀ :=
  exists_baseChangeCocharacter_eq_of_isAdicComplete_ker_of_finite_minimalPrimes
    (minimalPrimes.finite_of_isNoetherianRing R) (IsNoetherianRing.isNilpotent_nilradical R) hS l₀

end Cocharacter

end BialgHom
