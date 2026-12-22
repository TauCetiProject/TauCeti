/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.Chebotarev.Bauer.Basic
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Splitting
import TauCeti.NumberTheory.NumberField.ArtinSymbol
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.TotallyPositive
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Roots of unity in ray class fields and their Artin symbols

Let `K` be a number field and `𝔪` a modulus of `K` whose finite part is divisible by `(n)` and
whose infinite part contains every real place of `K`. Then the ray class field `K_𝔪` contains
every `n`-th root of unity of the separable closure of `K`
(`TauCeti.ClassFieldTheory.mem_rayClassField_of_pow_eq_one`), so `K(μ_n) ⊆ K_𝔪`. Ray-class
reciprocity acts on these roots of unity through the absolute norm: the Artin symbol of the ray
class of an integral ideal `𝔞` prime to `𝔪` sends `ζ` to `ζ ^ 𝔑𝔞`
(`TauCeti.ClassFieldTheory.rayClassArtinEquiv_idealClass_apply_of_pow_eq_one`).

For a totally complex field, such as an imaginary quadratic field, the condition at the real places
is empty, so `K_(n)` itself contains the `n`-th roots of unity
(`TauCeti.ClassFieldTheory.mem_rayClassField_spanNat_of_pow_eq_one`). This is the cyclotomic
part of the reciprocity law at a CM point: the constant functions `ℚ(ζ_n)` of the field of
level-`n` modular functions take their values in `K_(n)`, and a Galois automorphism acts on them
through the norm of the corresponding ideal.

The containment is proved by Bauer's criterion
(`IntermediateField.le_iff_eventually_splitCompletely_imp_splitCompletely`). A prime `𝔭` of `K`
away from `𝔪` splits completely in `K_𝔪` exactly when it has a generator `α ≡ 1 mod 𝔪` positive at
the real places of `𝔪` (`TauCeti.ClassFieldTheory.ncard_primesOver_rayClassField_eq_finrank_iff`).
Such an `α` is totally positive, so `𝔑𝔭 = N(α) ≡ N(1) = 1 mod n`, and the arithmetic Frobenius
at `𝔭`, which raises `n`-th roots of unity to the power `𝔑𝔭`, is trivial on `K(μ_n)`. So `𝔭`
splits completely in `K(μ_n)` too. The Artin action is the splitting law
(`TauCeti.ClassFieldTheory.isArithFrobAt_rayClassArtinMap_idealClass`) at primes, extended
multiplicatively.

## Main results

* `TauCeti.ClassFieldTheory.mem_rayClassField_of_pow_eq_one`: `μ_n ⊆ K_𝔪` when `(n) ∣ 𝔪` and `𝔪`
  carries every real place.
* `TauCeti.ClassFieldTheory.mem_rayClassField_spanNat_of_pow_eq_one`: `μ_n ⊆ K_(n)` for a totally
  complex field; in particular `K_(n)` has a primitive `n`-th root of unity
  (`TauCeti.ClassFieldTheory.exists_isPrimitiveRoot_rayClassField_spanNat`).
* `TauCeti.ClassFieldTheory.rayClassArtinEquiv_idealClass_apply_of_pow_eq_one`: the Artin symbol
  of `𝔞` raises `n`-th roots of unity in `K_𝔪` to the power `𝔑𝔞`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §6 (ray class fields; `K(μ_n)` lies in the
  ray class field of `(n)·∞`).
* D. A. Cox, *Primes of the Form x² + ny²*, Proposition 8.20 (Bauer's criterion).
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace TauCeti.GlobalNumberFields
open scoped NumberField IntermediateField

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {𝔪 : Modulus K} {n : ℕ}

/-- The level `n` avoids every prime outside the support of `𝔪`, when `(n)` divides the finite
part. -/
private theorem natCast_notMem_of_notMem_support
    (hn : 𝔪.finitePart ≤ Ideal.span {(n : 𝓞 K)}) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ 𝔪.support) : (n : 𝓞 K) ∉ v.asIdeal := fun h ↦
  hv ((𝔪.mem_support_iff v).mpr
    (Ideal.dvd_iff_le.mpr (hn.trans ((Ideal.span_singleton_le_iff_mem _).mpr h))))

/-- **A prime splitting completely in `K_𝔪` has norm `1` modulo `n`**, when `(n)` divides the
finite part of `𝔪` and `𝔪` carries every real place. -/
private theorem natCast_absNorm_eq_one_of_ncard_primesOver_rayClassField_eq_finrank
    (hn : 𝔪.finitePart ≤ Ideal.span {(n : 𝓞 K)})
    (hinf : ∀ w : {w : InfinitePlace K // w.IsReal}, w ∈ 𝔪.infinitePart)
    (J : integralIdealsPrimeTo 𝔪) [(J : Ideal (𝓞 K)).IsMaximal]
    (hJ : ((J : Ideal (𝓞 K)).primesOver (𝓞 (rayClassField 𝔪))).ncard =
      Module.finrank K (rayClassField 𝔪)) :
    (Ideal.absNorm (J : Ideal (𝓞 K)) : ZMod n) = 1 := by
  obtain ⟨α, hα1, hαpos, hJα⟩ := (ncard_primesOver_rayClassField_eq_finrank_iff 𝔪 J).mp hJ
  have hα0 : (α : K) ≠ 0 :=
    RingOfIntegers.coe_ne_zero_iff.mpr (ne_zero_of_coe_eq_span_singleton hJα)
  -- `α` is positive at every real place, so `N(α) > 0`; and `α ≡ 1 mod n`.
  have hpos : (0 : ℚ) < Algebra.norm ℤ α := by
    rw [Algebra.coe_norm_int]
    exact norm_pos_of_isTotallyPositive hα0 <|
      isTotallyPositive_iff.mpr fun w hw ↦ hαpos ⟨w, hw⟩ (hinf ⟨w, hw⟩)
  rw [hJα, Ideal.natCast_absNorm_span_singleton_eq_of_sub_mem (by simpa using hpos.le) (hn hα1),
    Ideal.span_singleton_one, Ideal.absNorm_top, Nat.cast_one]

/-- **`K(ζ) ⊆ K_𝔪` for a primitive `n`-th root of unity `ζ`**, when `(n)` divides the finite part
of `𝔪` and `𝔪` carries every real place. -/
private theorem adjoin_le_rayClassField_of_isPrimitiveRoot
    (hn : 𝔪.finitePart ≤ Ideal.span {(n : 𝓞 K)})
    (hinf : ∀ w : {w : InfinitePlace K // w.IsReal}, w ∈ 𝔪.infinitePart)
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ n) :
    K⟮ζ⟯ ≤ rayClassField 𝔪 := by
  have : NeZero n := ⟨fun h ↦ 𝔪.finitePart_ne_bot (le_bot_iff.mp (by simpa [h] using hn))⟩
  have := hζ.intermediateField_adjoin_isCyclotomicExtension K
  have : NumberField K⟮ζ⟯ := IsCyclotomicExtension.numberField {n} K _
  have : IsGalois K K⟮ζ⟯ := IsCyclotomicExtension.isGalois {n} K _
  rw [IntermediateField.le_iff_eventually_splitCompletely_imp_splitCompletely]
  refine Filter.eventually_cofinite.mpr (𝔪.support.finite_toSet.subset fun v hv ↦ ?_)
  by_contra hvm
  refine hv fun hsplit ↦ ?_
  let J : integralIdealsPrimeTo 𝔪 :=
    ⟨v.asIdeal, NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr
      (Ideal.isPrimeTo_asIdeal_iff.mpr hvm)⟩
  have : (J : Ideal (𝓞 K)).IsMaximal := v.isMaximal
  have hnv : (n : 𝓞 K) ∉ v.asIdeal := natCast_notMem_of_notMem_support hn hvm
  have hnorm := natCast_absNorm_eq_one_of_ncard_primesOver_rayClassField_eq_finrank hn hinf J hsplit
  -- `K(ζ)/K` is unramified above `v`, so complete splitting is a trivial Artin symbol.
  have hur : ∀ (Q : Ideal (𝓞 K⟮ζ⟯)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q := fun Q _ _ ↦
    IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem _ n hnv Q
  rw [← artinSymbol_eq_one_iff_ncard_primesOver_eq_finrank v.asIdeal hur]
  obtain ⟨Q, hQ, hQv⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 K⟮ζ⟯)))
  have : Q.IsPrime := hQ
  have : Q.LiesOver v.asIdeal := hQv
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt K Q (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
  rw [artinSymbol_eq_mk_of_isArithFrobAt v.asIdeal hur Q σ hσ, ConjClasses.one_eq_mk_one]
  -- The Frobenius raises `ζ` to the power `𝔑v ≡ 1 mod n`, so it fixes the generator `ζ`.
  have hgen : IsPrimitiveRoot (IntermediateField.AdjoinSimple.gen K ζ) n :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
  have hmod : Ideal.absNorm v.asIdeal % n = 1 % n := by
    rw [← ZMod.natCast_eq_natCast_iff', hnorm, Nat.cast_one]
  have hσζ : σ (IntermediateField.AdjoinSimple.gen K ζ) =
      IntermediateField.AdjoinSimple.gen K ζ := by
    rw [hσ.apply_eq_pow_absNorm_of_pow_eq_one hgen.pow_eq_one v hnv Q,
      pow_eq_pow_mod _ hgen.pow_eq_one, hmod, ← pow_eq_pow_mod _ hgen.pow_eq_one, pow_one]
  have hσ1 : σ = 1 := by
    have h : (σ : K⟮ζ⟯ →ₐ[K] K⟮ζ⟯) = AlgHom.id K K⟮ζ⟯ :=
      IntermediateField.adjoin_algHom_ext K fun x hx ↦ by
        obtain rfl := Set.mem_singleton_iff.mp hx
        exact hσζ
    exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun h x
  rw [hσ1]

/-- **The ray class field of `𝔪` contains the `n`-th roots of unity** when `(n)` divides the finite
part of `𝔪` and `𝔪` carries every real place of `K`: every `ζ` in the separable closure of `K`
with `ζ ^ n = 1` lies in `K_𝔪`, so `K(μ_n) ⊆ K_𝔪`. -/
theorem mem_rayClassField_of_pow_eq_one (hn : 𝔪.finitePart ≤ Ideal.span {(n : 𝓞 K)})
    (hinf : ∀ w : {w : InfinitePlace K // w.IsReal}, w ∈ 𝔪.infinitePart)
    {ζ : SeparableClosure K} (hζ : ζ ^ n = 1) : ζ ∈ rayClassField 𝔪 := by
  -- `ζ` is a primitive root of unity of order dividing `n`, and `(n) ∣ 𝔪` passes to that order.
  have hord : 𝔪.finitePart ≤ Ideal.span {((orderOf ζ : ℕ) : 𝓞 K)} :=
    hn.trans (Ideal.span_singleton_le_span_singleton.mpr
      (Nat.cast_dvd_cast (orderOf_dvd_of_pow_eq_one hζ)))
  exact adjoin_le_rayClassField_of_isPrimitiveRoot hord hinf (IsPrimitiveRoot.orderOf ζ)
    (IntermediateField.mem_adjoin_simple_self K ζ)

/-- **The ray class field of `(n)` of a totally complex field contains the `n`-th roots of
unity.** In particular, for an imaginary quadratic field `K`, `K(μ_n) ⊆ K_(n)`. -/
theorem mem_rayClassField_spanNat_of_pow_eq_one [IsTotallyComplex K] [NeZero n]
    {ζ : SeparableClosure K} (hζ : ζ ^ n = 1) : ζ ∈ rayClassField (Modulus.spanNat K n) :=
  mem_rayClassField_of_pow_eq_one (Modulus.spanNat_finitePart (K := K) n).le
    (fun w ↦ absurd w.property (not_isReal_of_isTotallyComplex w.val)) hζ

variable (K n) in
/-- The ray class field of `(n)` of a totally complex field contains a primitive `n`-th root of
unity. -/
theorem exists_isPrimitiveRoot_rayClassField_spanNat [IsTotallyComplex K] [NeZero n] :
    ∃ ζ : rayClassField (Modulus.spanNat K n), IsPrimitiveRoot ζ n := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n (SeparableClosure K))
    (Polynomial.degree_cyclotomic_pos n _ (NeZero.pos n)).ne'
  rw [Polynomial.isRoot_cyclotomic_iff_charZero (NeZero.pos n)] at hζ
  exact ⟨⟨ζ, mem_rayClassField_spanNat_of_pow_eq_one hζ.pow_eq_one⟩,
    hζ.of_map_of_injective (f := (rayClassField (Modulus.spanNat K n)).val) Subtype.val_injective⟩

/-- The Artin symbol of a prime `𝔭` outside the support of `𝔪` raises `n`-th roots of unity of
`K_𝔪` to the power `𝔑𝔭`: it is an arithmetic Frobenius at `𝔭`. -/
private theorem rayClassArtinEquiv_idealClass_apply_of_pow_eq_one_of_notMem_support
    (hn : 𝔪.finitePart ≤ Ideal.span {(n : 𝓞 K)}) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ 𝔪.support) {ζ : rayClassField 𝔪} (hζ : ζ ^ n = 1) :
    rayClassArtinEquiv 𝔪 (idealClass 𝔪 ⟨v.asIdeal,
      NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr
        (Ideal.isPrimeTo_asIdeal_iff.mpr hv)⟩) ζ = ζ ^ Ideal.absNorm v.asIdeal := by
  obtain ⟨Q, hQ, hQv⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 (rayClassField 𝔪))))
  have : Q.IsPrime := hQ
  have : Q.LiesOver v.asIdeal := hQv
  rw [rayClassArtinEquiv_apply]
  exact (isArithFrobAt_rayClassArtinMap_idealClass (isAdmissibleModulus_rayClassField 𝔪) _ Q
    ).apply_eq_pow_absNorm_of_pow_eq_one hζ v (natCast_notMem_of_notMem_support hn hv) Q

/-- **Ray-class reciprocity on roots of unity**: when `(n)` divides the finite part of `𝔪`, the
Artin symbol of the ray class of an integral ideal `𝔞` prime to `𝔪` raises every `n`-th root of
unity of `K_𝔪` to the power `𝔑𝔞`. -/
theorem rayClassArtinEquiv_idealClass_apply_of_pow_eq_one
    (hn : 𝔪.finitePart ≤ Ideal.span {(n : 𝓞 K)}) (J : integralIdealsPrimeTo 𝔪)
    {ζ : rayClassField 𝔪} (hζ : ζ ^ n = 1) :
    rayClassArtinEquiv 𝔪 (idealClass 𝔪 J) ζ = ζ ^ Ideal.absNorm (J : Ideal (𝓞 K)) := by
  obtain ⟨I, hI⟩ := J
  -- Induct over the factorization of `I` into primes outside the support of `𝔪`.
  refine Ideal.IsPrimeTo.induction_on (motive := fun I ↦ ∀ hI : I ∈ integralIdealsPrimeTo 𝔪,
      rayClassArtinEquiv 𝔪 (idealClass 𝔪 ⟨I, hI⟩) ζ = ζ ^ Ideal.absNorm I)
    (NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mp hI) (fun hI ↦ ?_)
    (fun v I hv hIS ih hvI ↦ ?_) hI
  · have h1 : (⟨⊤, hI⟩ : integralIdealsPrimeTo 𝔪) = 1 := Subtype.ext Ideal.one_eq_top.symm
    simp [h1]
  · have hI := NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr hIS
    let P : integralIdealsPrimeTo 𝔪 := ⟨v.asIdeal,
      NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr
        (Ideal.isPrimeTo_asIdeal_iff.mpr hv)⟩
    -- The Artin symbol of `v * I` is the composite of those of `v` and of `I`.
    have hmul : (⟨v.asIdeal * I, hvI⟩ : integralIdealsPrimeTo 𝔪) = P * ⟨I, hI⟩ := rfl
    calc rayClassArtinEquiv 𝔪 (idealClass 𝔪 ⟨v.asIdeal * I, hvI⟩) ζ
        = rayClassArtinEquiv 𝔪 (idealClass 𝔪 P)
            (rayClassArtinEquiv 𝔪 (idealClass 𝔪 ⟨I, hI⟩) ζ) := by
          simp only [hmul, map_mul, AlgEquiv.mul_apply]
      _ = (ζ ^ Ideal.absNorm v.asIdeal) ^ Ideal.absNorm I := by
          rw [ih hI, map_pow,
            rayClassArtinEquiv_idealClass_apply_of_pow_eq_one_of_notMem_support hn hv hζ]
      _ = ζ ^ Ideal.absNorm (v.asIdeal * I) := by rw [map_mul, pow_mul]

end TauCeti.ClassFieldTheory
