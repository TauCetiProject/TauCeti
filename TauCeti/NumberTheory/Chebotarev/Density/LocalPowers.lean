/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.Cyclotomic.Exceptional
import Mathlib.FieldTheory.AbelRuffini
import TauCeti.FieldTheory.PowerDescent
import TauCeti.NumberTheory.Chebotarev.Density.ResidueDegree
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.RingTheory.RootsOfUnity.Adjoin
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Local and global `n`-th powers via Chebotarev density

Let `K` be a number field, `T` a finite set of finite places of `K`, and `n ≥ 1`. This file gives a
sufficient condition for the local-global principle for `n`-th powers: if `x ∈ K` is an `n`-th power
in `K_w` for every finite place `w ∉ T`, and `8 ∤ n` or `K` is not exceptional, then `x` is an
`n`-th power in `K`. The Grunwald–Wang theorem gives the principle in more cases; the cases with
`8 ∣ n` and `K` exceptional are not treated here. Under the condition, the kernel of
`Kˣ / (Kˣ)ⁿ → ∏_{w ∉ T} K_wˣ / (K_wˣ)ⁿ` is trivial. Only the places `w ∉ T` of prime absolute norm
(residue degree one) are used.

The condition on `n` cannot be dropped: `16` is an eighth power in `ℚ_p` for every odd prime `p`,
but not in `ℚ`. All odd `n` satisfy the condition, and so do all `n` when `-1` or `-2` is a square
in `K` (`TauCeti.IsExceptional.not_of_sqrt_neg_one_mem`,
`TauCeti.IsExceptional.not_of_sqrt_neg_two_mem`).

## Proof

Let `f ∈ K[X]` split in a finite Galois extension `M / K`. By Chebotarev's theorem every
`τ ∈ Gal(M / K)` is a Frobenius element at a prime `Q` of `M` over some `w ∉ T` of prime absolute
norm. A root of `f` in `K_w` comes from a root of `f` in `M`, and `τ` fixes this root because it
lies in the decomposition group of `Q`.

Apply this to `f = X ^ n - x` and its splitting field `M`. Every automorphism of `M / K` fixes an
`n`-th root of `x`. If `K(μ_n) / K` is cyclic, a root fixed by a lift of a generator lies in `K`
(`IntermediateField.exists_pow_eq_of_forall_exists_apply_eq`). The fixed roots are needed here: an
`n`-th power in `K(μ_n)` need not be one in `K`. For example, `-4 = (1 + i) ^ 4` is a fourth power
in `ℚ(μ_4) = ℚ(i)`, but not in `ℚ`.

For a prime power `n = p ^ r` the extension `K(μ_n) / K` is cyclic if `p` is odd, if `n ∣ 4`, or if
`K` is not exceptional. The general case follows by writing `n` as a product of coprime factors.

## Main results

All are in the namespace `NumberField.Chebotarev`.

* `exists_aeval_eq_zero_apply_eq_of_forall_adicCompletion`: if a polynomial over `K` splits in `M`
  and has a root in `K_w` for all `w ∉ T` of prime absolute norm, then every element of
  `Gal(M / K)` fixes one of its roots.
* `exists_pow_eq_of_isCyclic_of_forall_adicCompletion`: the local-global principle for `n`-th powers
  when `K(μ_n) / K` is cyclic.
* `exists_pow_eq_of_forall_adicCompletion`: the local-global principle for `n`-th powers when
  `8 ∤ n` or `K` is not exceptional.
* `exists_notMem_range_powMonoidHom_adicCompletion_of_notMem_range_powMonoidHom`: for a prime `p`, a
  unit `x ∈ Kˣ` that is not a `p`-th power in `Kˣ` fails to be a `p`-th power in `K_wˣ` for some
  finite place `w` outside any given finite set `T` and having prime absolute norm.

## References

* E. Artin and J. Tate, *Class Field Theory* (1968), Chapter X.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §13.
-/

public noncomputable section

open IsDedekindDomain NumberField Polynomial
open scoped AdicCompletionExtension Pointwise

namespace NumberField.Chebotarev

variable {K : Type*} [Field K] [NumberField K]

/-- **Local roots give fixed roots.** Let `M / K` be a Galois extension of number fields and
`f ∈ K[X]` a polynomial that splits in `M`. If `f` has a root in `K_w` for every finite
place `w` of prime absolute norm outside a finite set `T`, then every automorphism of `M / K`
fixes a root of `f` in `M`. The root may depend on the automorphism. -/
theorem exists_aeval_eq_zero_apply_eq_of_forall_adicCompletion
    {M : Type*} [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
    {T : Set (HeightOneSpectrum (𝓞 K))} (hT : T.Finite) {f : K[X]}
    (hf : (f.map (algebraMap K M)).Splits)
    (h : ∀ w : HeightOneSpectrum (𝓞 K), w ∉ T → (Ideal.absNorm w.asIdeal).Prime →
      ∃ c : w.adicCompletion K, aeval c f = 0) (τ : Gal(M/K)) :
    ∃ y : M, aeval y f = 0 ∧ τ y = y := by
  rcases eq_or_ne f 0 with rfl | hf0
  · exact ⟨0, by simp, map_zero τ⟩
  obtain ⟨w, hwT, hw_prime, hw_frob⟩ :=
    exists_notMem_prime_absNorm_mem_frobeniusPrimeSet hT (ConjClasses.mk τ)
  obtain ⟨⟨Qideal, hQ_prime, hQ_over⟩, hτ_frob⟩ :=
    exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hw_frob
  let Q : HeightOneSpectrum (𝓞 M) :=
    ⟨Qideal, hQ_prime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Qideal⟩
  have : Q.asIdeal.LiesOver w.asIdeal := hQ_over
  obtain ⟨c, hc⟩ := h w hwT hw_prime
  -- The root `c` of `f` in `K_w` comes from a root `y` in `M`, since `f` splits in `M`.
  have hroot : algebraMap (w.adicCompletion K) (Q.adicCompletion M) c ∈
      f.rootSet (Q.adicCompletion M) := by
    rw [mem_rootSet_of_ne hf0, Polynomial.aeval_algebraMap_apply, hc, map_zero]
  rw [← hf.image_rootSet_algebraMap] at hroot
  obtain ⟨y, hy, hyc⟩ := hroot
  exact ⟨y, (mem_rootSet_of_ne hf0).1 hy,
    HeightOneSpectrum.apply_eq_self_of_algebraMap_mem_range (v := w) (w := Q)
      ⟨τ, IsArithFrobAt.mem_stabilizer hτ_frob⟩ ⟨c, hyc.symm⟩⟩

/-- **Local-global principle for `n`-th powers, cyclic case.** Let `K` be a number field such that
`K(μ_n) / K` is cyclic, and let `T` be a finite set of finite places of `K`. If `x ∈ K` is an `n`-th
power in `K_w` for every finite place `w ∉ T` of prime absolute norm, then `x` is an `n`-th power
in `K`. -/
theorem exists_pow_eq_of_isCyclic_of_forall_adicCompletion {n : ℕ} [NeZero n]
    [IsCyclic Gal(CyclotomicField n K/K)]
    {T : Set (HeightOneSpectrum (𝓞 K))} (hT : T.Finite) {x : K}
    (hx : ∀ w : HeightOneSpectrum (𝓞 K), w ∉ T → (Ideal.absNorm w.asIdeal).Prime →
      ∃ c : w.adicCompletion K, c ^ n = algebraMap K (w.adicCompletion K) x) :
    ∃ z : K, z ^ n = x := by
  classical
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, zero_pow (NeZero.ne n)⟩
  let f : K[X] := X ^ n - C x
  let M := f.SplittingField
  have : NumberField M := .of_module_finite K M
  have : IsGalois K M := {}
  obtain ⟨ζ, hζ⟩ := IsPrimitiveRoot.exists_iff_splits_X_pow_sub_one.mpr <| by
    simpa using splits_X_pow_sub_one_of_X_pow_sub_C _ n hx0 (SplittingField.splits f)
  let L : IntermediateField K M := IntermediateField.adjoin K {ζ}
  have : IsCyclotomicExtension {n} K L := hζ.intermediateField_adjoin_isCyclotomicExtension K
  have : Normal K L := (IsCyclotomicExtension.isGalois {n} K L).to_normal
  have : IsCyclic Gal(L/K) := (AlgEquiv.autCongr
    (IsCyclotomicExtension.algEquiv {n} K (CyclotomicField n K) L)).isCyclic.1 inferInstance
  refine L.exists_pow_eq_of_forall_exists_apply_eq
    (fun η hη ↦ hζ.mem_adjoin_of_pow_eq_one (F := K) hη) fun τ ↦ ?_
  obtain ⟨y, hy, hτy⟩ := exists_aeval_eq_zero_apply_eq_of_forall_adicCompletion hT
    (f := X ^ n - C x) (SplittingField.splits f)
    (fun w hw hw' ↦ (hx w hw hw').imp fun c hc ↦ by simp [hc]) τ
  exact ⟨y, by simpa [sub_eq_zero] using hy, hτy⟩

/-- **Local-global principle for `n`-th powers.** Let `K` be a number field, `T` a finite set of
finite places of `K`, and `n ≥ 1` such that `8 ∤ n` or `K` is not exceptional. If `x ∈ K` is an
`n`-th power in `K_w` for every finite place `w ∉ T` of prime absolute norm, then `x` is an `n`-th
power in `K`.

This covers every odd `n`, and every `n ≥ 1` when `-1` is a square in `K`. Some condition is needed:
`16` is an eighth power in `ℚ_p` for every odd prime `p`, but not in `ℚ`. -/
theorem exists_pow_eq_of_forall_adicCompletion {n : ℕ} (hn : n ≠ 0)
    (h8 : ¬ 8 ∣ n ∨ ¬ TauCeti.IsExceptional K)
    {T : Set (HeightOneSpectrum (𝓞 K))} (hT : T.Finite) {x : K}
    (hx : ∀ w : HeightOneSpectrum (𝓞 K), w ∉ T → (Ideal.absNorm w.asIdeal).Prime →
      ∃ c : w.adicCompletion K, c ^ n = algebraMap K (w.adicCompletion K) x) :
    ∃ z : K, z ^ n = x := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hn
  | one => exact ⟨x, pow_one x⟩
  | prime_pow p r hp _ =>
    have : NeZero (p ^ r) := ⟨hn⟩
    have : IsCyclic Gal(CyclotomicField (p ^ r) K/K) := by
      by_cases hu : IsCyclic (ZMod (p ^ r))ˣ
      · exact IsCyclotomicExtension.isCyclic_aut (n := p ^ r) K (CyclotomicField (p ^ r) K)
      -- Otherwise `p = 2` and `3 ≤ r`, so `K` is not exceptional.
      obtain rfl : p = 2 := by_contra fun hp2 ↦ hu (ZMod.isCyclic_units_of_prime_pow p hp hp2 r)
      have hr : 3 ≤ r := not_le.1 (mt (ZMod.isCyclic_units_two_pow_iff r).2 hu)
      have h8r : 8 ∣ 2 ^ r := (dvd_of_eq (by norm_num : 8 = 2 ^ 3)).trans (pow_dvd_pow 2 hr)
      exact by_contra fun hc ↦ h8.resolve_left (not_not_intro h8r)
        (.of_not_isCyclic r (CyclotomicField (2 ^ r) K) hc)
    exact exists_pow_eq_of_isCyclic_of_forall_adicCompletion hT hx
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨y, hy⟩ := iha (by lia) (h8.imp_left (mt fun h ↦ h.mul_right b))
      fun w hw hw' ↦ (hx w hw hw').elim fun c hc ↦ ⟨c ^ b, by rw [← pow_mul, mul_comm b a, hc]⟩
    obtain ⟨z, hz⟩ := ihb (by lia) (h8.imp_left (mt fun h ↦ h.mul_left a))
      fun w hw hw' ↦ (hx w hw hw').elim fun c hc ↦ ⟨c ^ a, by rw [← pow_mul, hc]⟩
    obtain ⟨t, rfl, -⟩ := (pow_eq_pow_iff_of_coprime hab).1 (hy.trans hz.symm)
    exact ⟨t, by rw [mul_comm a b, pow_mul, hy]⟩

/-- A unit is an `n`-th power of a unit exactly when it is an `n`-th power. -/
private theorem mem_range_powMonoidHom_iff {F : Type*} [Field F] {n : ℕ} {u : Fˣ} :
    u ∈ (powMonoidHom n : Fˣ →* Fˣ).range ↔ ∃ c : F, c ^ n = u := by
  simp only [MonoidHom.mem_range, powMonoidHom_apply]
  exact (exists_congr fun _ ↦ eq_comm).trans
    (exists_unit_eq_pow_iff.trans (exists_congr fun _ ↦ eq_comm))

/-- **A non-`p`-th power in `Kˣ` fails to be a local `p`-th power at a degree-one prime outside
any finite set.** Let `p` be prime, `T` a finite set of finite places of a number field `K`, and
`x ∈ Kˣ` not a `p`-th power in `Kˣ`. Then there is a finite place `w ∉ T` of prime absolute norm
such that the image of `x` in `K_wˣ` is not a `p`-th power. -/
theorem exists_notMem_range_powMonoidHom_adicCompletion_of_notMem_range_powMonoidHom
    {p : ℕ} (hp : p.Prime)
    {T : Set (HeightOneSpectrum (𝓞 K))} (hT : T.Finite) {x : Kˣ}
    (hx : x ∉ (powMonoidHom p : Kˣ →* Kˣ).range) :
    ∃ w : HeightOneSpectrum (𝓞 K), w ∉ T ∧ (Ideal.absNorm w.asIdeal).Prime ∧
      Units.map (algebraMap K (w.adicCompletion K)).toMonoidHom x ∉
        (powMonoidHom p : (w.adicCompletion K)ˣ →* (w.adicCompletion K)ˣ).range := by
  rw [mem_range_powMonoidHom_iff] at hx
  by_contra! h
  have h8 : ¬ 8 ∣ p := fun h8 ↦ by
    have : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (by lia)
    lia
  exact hx <| exists_pow_eq_of_forall_adicCompletion hp.ne_zero (.inl h8) hT
    fun w hw hw' ↦ mem_range_powMonoidHom_iff.1 (h w hw hw')

end NumberField.Chebotarev
