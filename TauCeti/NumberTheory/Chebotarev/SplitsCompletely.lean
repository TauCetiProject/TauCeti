/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
public import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction
import TauCeti.NumberTheory.NumberField.Frobenius.Tower
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure

/-!
# The completely split primes as the identity Artin fibre

Let `L / K` be a finite Galois extension of number fields. Among the fibres of the Artin class
studied in `TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet`, the fibre of the identity class
`1` is distinguished: it consists exactly of the primes of `𝓞 K` that split completely in `L`.

Two readings of membership in `frobeniusPrimeSet K L 1` are recorded. The residue-degree reading
asks for a prime `𝔭` unramified in `L`, and says that `f(Q/𝔭)` is `1` at one — hence, since
`L / K` is Galois, at every — prime `Q` of `𝓞 L` above `𝔭`. The counting reading needs no
hypothesis at all: `𝔭` carries the identity Artin class exactly when `𝓞 L` has the full
complement of `[L : K]` primes above `𝔭`.

That asymmetry is the point of the file. A full complement of primes above `𝔭` already forces
the ramification index at every prime above `𝔭` to be `1`, hence forces `𝔭` to be unramified —
that is `Ideal.isUnramifiedAt_of_ncard_primesOver_eq_finrank`, in
`TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic`. So the counting characterization and its
set-level corollary both stand unconditionally, and `frobeniusPrimeSet K L 1` is the set of
completely split primes on the nose, with no finite exceptional set to discard.

## Main results

* `NumberField.Chebotarev.mem_frobeniusPrimeSet_one_iff_inertiaDeg_eq_one`: for `𝔭` unramified
  in `L`, membership in the identity fibre is residue degree one at a prime above `𝔭`.
* `NumberField.Chebotarev.mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank`: the same
  membership, read as a count of the primes above `𝔭`.
* `NumberField.Chebotarev.inertiaDeg_eq_one_of_mem_frobeniusPrimeSet_one`: a member of the
  identity fibre has residue degree one at *every* prime above it.
* `NumberField.Chebotarev.frobeniusPrimeSet_one_eq_setOf_ncard_primesOver_eq_finrank`: as a set,
  the identity fibre is the primes of `𝓞 K` with `[L : K]` primes of `𝓞 L` above them.
* `NumberField.Chebotarev.ncard_primesOver_eq_finrank_of_forall_conj_mem_fixingSubgroup`: over
  `ℚ`, the primes of the Frobenius fibre of `σ ∈ Gal(N/ℚ)` split completely in a subfield `F` of a
  Galois extension `N` if all conjugates of `σ` fix `F`.
* `NumberField.Chebotarev.ncard_primesOver_eq_finrank_of_mem_frobeniusPrimeSet`: over `ℚ`,
  complete splitting in a subfield `F` of a Galois extension `N` passes from a rational prime `p`
  to every prime of the Frobenius fibre of a Frobenius element of `N` above `p`.
* `NumberField.Chebotarev.inertia_eq_bot_and_exists_restrictNormal_eq_of_mem_frobeniusPrimeSet`:
  at a prime in the Frobenius fibre of `σ ∈ Gal(N/ℚ)` that splits completely in `F`, the Frobenius
  elements of a Galois extension `E / F` inside `N` are restrictions of automorphisms of `N / F`
  that are conjugate to `σ` over `ℚ`.
* `NumberField.Chebotarev.inertia_eq_bot_and_exists_isArithFrobAt_of_mem_frobeniusPrimeSet`: when
  `σ` is a Frobenius element above a prime `p` that splits completely in `F`, the Frobenius
  elements of `E / F` at the primes above a prime of the fibre are Frobenius elements at primes
  above `p`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter I, §9, where the Frobenius at an unramified
  prime is trivial exactly when that prime splits completely.
-/

public section

open Ideal
open scoped NumberField

open IsDedekindDomain (HeightOneSpectrum)

namespace NumberField


variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

namespace Chebotarev

/-- **The identity fibre is residue degree one.** For `𝔭` unramified in `L` and `Q` a prime of
`𝓞 L` above `𝔭`, the prime `𝔭` carries the identity Artin class exactly when `f(Q/𝔭) = 1`.

The residue degree is common to all primes above `𝔭`, so the choice of `Q` is immaterial; see
`inertiaDeg_eq_one_of_mem_frobeniusPrimeSet_one`. -/
theorem mem_frobeniusPrimeSet_one_iff_inertiaDeg_eq_one {𝔭 : HeightOneSpectrum (𝓞 K)}
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal] :
    𝔭 ∈ frobeniusPrimeSet K L 1 ↔ Q.inertiaDeg (𝓞 K) = 1 :=
  (mem_frobeniusPrimeSet_iff_artinSymbol_eq hur 1).trans
    (artinSymbol_eq_one_iff_inertiaDeg_eq_one 𝔭.asIdeal hur Q)

-- The conditional form, kept private: it is the direct specialisation of the general fibre
-- description, which carries an unramifiedness hypothesis, and the unconditional statement
-- below is derived from it by supplying that witness from each side of the iff.
private theorem mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank_of_isUnramified
    {𝔭 : HeightOneSpectrum (𝓞 K)}
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q) :
    𝔭 ∈ frobeniusPrimeSet K L 1 ↔ (𝔭.asIdeal.primesOver (𝓞 L)).ncard = Module.finrank K L :=
  (mem_frobeniusPrimeSet_iff_artinSymbol_eq hur 1).trans
    (artinSymbol_eq_one_iff_ncard_primesOver_eq_finrank 𝔭.asIdeal hur)

/-- **The identity fibre is complete splitting.** A height-one prime of `𝓞 K` carries the
identity Artin class in `L` exactly when `𝓞 L` has `[L : K]` primes above it.

No unramifiedness hypothesis is needed: complete splitting already implies it, so requiring it
separately would be redundant. -/
-- Deliberately not `@[simp]`: `mem_frobeniusPrimeSet_iff` is already `@[simp]` and rewrites this
-- left-hand side to the existential over an unramifiedness witness first, so the tag would leave
-- this out of simp-normal form and fail `simpNF`.
theorem mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank
    {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ frobeniusPrimeSet K L 1 ↔ (𝔭.asIdeal.primesOver (𝓞 L)).ncard = Module.finrank K L :=
  ⟨fun h ↦ (mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank_of_isUnramified
      (isUnramifiedAt_of_mem_frobeniusPrimeSet h)).mp h,
    fun hcard ↦ (mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank_of_isUnramified
      (isUnramifiedAt_of_ncard_primesOver_eq_finrank 𝔭.asIdeal hcard)).mpr hcard⟩

/-- **Residue degree one at every prime above.** A member of the identity fibre has residue
degree `1` at each prime of `𝓞 L` lying over it, not merely at one of them. -/
theorem inertiaDeg_eq_one_of_mem_frobeniusPrimeSet_one {𝔭 : HeightOneSpectrum (𝓞 K)}
    (h : 𝔭 ∈ frobeniusPrimeSet K L 1) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal] :
    Q.inertiaDeg (𝓞 K) = 1 :=
  (mem_frobeniusPrimeSet_one_iff_inertiaDeg_eq_one
    (isUnramifiedAt_of_mem_frobeniusPrimeSet h) Q).mp h

/-- **The identity fibre is exactly the completely split primes.** A height-one prime of `𝓞 K`
carries the identity Artin class in `L` if and only if `𝓞 L` has `[L : K]` primes above it.

Complete splitting is therefore a fibre of the Artin class with no exceptional set attached, so
a density statement for the fibre is a density statement for the completely split primes. -/
theorem frobeniusPrimeSet_one_eq_setOf_ncard_primesOver_eq_finrank :
    frobeniusPrimeSet K L 1 = {𝔭 | (𝔭.asIdeal.primesOver (𝓞 L)).ncard = Module.finrank K L} :=
  Set.ext fun _ ↦ mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank

/-- **Complete splitting in a Frobenius fibre.** Let `N / ℚ` be a finite Galois extension and `F`
a number field embedded in `N`. If every conjugate of `σ ∈ Gal(N/ℚ)` fixes the image of `F`, then
every prime in the Frobenius fibre of `σ` over `ℚ` splits completely in `F`: its decomposition
groups are generated by conjugates of `σ`. -/
theorem ncard_primesOver_eq_finrank_of_forall_conj_mem_fixingSubgroup {F N : Type*} [Field F]
    [NumberField F] [Field N] [NumberField N] [Algebra F N] [IsGalois ℚ N] {σ : N ≃ₐ[ℚ] N}
    (hσ : ∀ γ : N ≃ₐ[ℚ] N,
      γ * σ * γ⁻¹ ∈ (IsScalarTower.toAlgHom ℚ F N).fieldRange.fixingSubgroup)
    {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ∈ frobeniusPrimeSet ℚ N (ConjClasses.mk σ)) :
    ((span {((absNorm v.asIdeal : ℕ) : ℤ)}).primesOver (𝓞 F)).ncard = Module.finrank ℚ F := by
  have : Fact (absNorm v.asIdeal).Prime := ⟨Rat.HeightOneSpectrum.prime_absNorm_asIdeal v⟩
  refine (ncard_primesOver_span_eq_finrank_iff_forall_stabilizer_le (N := N) _).mpr
    fun Q hQ ↦ ?_
  have := hQ.1
  have := hQ.2
  have := Rat.HeightOneSpectrum.liesOver_of_liesOver_span_absNorm v Q
  have := isUnramifiedAt_of_mem_frobeniusPrimeSet hv Q
  -- The decomposition group above the prime is generated by a conjugate of `σ`.
  obtain ⟨γ, hγ⟩ := exists_isArithFrobAt_conj_of_mem_frobeniusPrimeSet_mk hv Q
  rw [← zpowers_eq_stabilizer_of_isArithFrobAt Q hγ, Subgroup.zpowers_le]
  exact hσ γ

open scoped Pointwise in
/-- **Complete splitting propagates along a Frobenius fibre.** Let `N / ℚ` be a finite Galois
extension and `F` a number field embedded in `N`. If a rational prime `p` splits completely in `F`
and `σ` is a Frobenius element at a prime of `𝓞 N` above `p`, then every prime in the Frobenius
fibre of `σ` over `ℚ` splits completely in `F`: the conjugates of `σ` lie in decomposition groups
above `p`, which fix `F`. The prime `p` may be ramified in `N`. -/
theorem ncard_primesOver_eq_finrank_of_mem_frobeniusPrimeSet {F N : Type*} [Field F]
    [NumberField F] [Field N] [NumberField N] [Algebra F N] [IsGalois ℚ N] (p : ℕ) [Fact p.Prime]
    (hp : ((span {(p : ℤ)}).primesOver (𝓞 F)).ncard = Module.finrank ℚ F)
    (Q₀ : Ideal (𝓞 N)) [Q₀.IsPrime] [Q₀.LiesOver (span {(p : ℤ)})] {σ : N ≃ₐ[ℚ] N}
    (hσ : IsArithFrobAt ℤ σ Q₀) {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∈ frobeniusPrimeSet ℚ N (ConjClasses.mk σ)) :
    ((span {((absNorm v.asIdeal : ℕ) : ℤ)}).primesOver (𝓞 F)).ncard = Module.finrank ℚ F :=
  ncard_primesOver_eq_finrank_of_forall_conj_mem_fixingSubgroup (fun γ ↦
    (ncard_primesOver_span_eq_finrank_iff_forall_stabilizer_le (N := N) p).mp hp (γ • Q₀)
      ⟨inferInstance, inferInstance⟩ (hσ.conj γ).mem_stabilizer) hv

/-- **Frobenius elements at a completely split prime of a Frobenius fibre.** Let `N / ℚ` be a
finite Galois extension containing a Galois extension `E / F` of number fields, and let `v` be a
prime in the Frobenius fibre of `σ ∈ Gal(N/ℚ)` whose norm splits completely in `F`. At every prime
`Q` of `𝓞 E` above `v` the inertia group of `E / F` is trivial, and every arithmetic Frobenius
element of `Gal(E/F)` at `Q` is the restriction to `E` of an automorphism `ψ` of `N / F` which,
read over `ℚ`, is a conjugate of `σ`. -/
theorem inertia_eq_bot_and_exists_restrictNormal_eq_of_mem_frobeniusPrimeSet {F E N : Type*}
    [Field F] [NumberField F] [Field E] [Algebra F E] [IsGalois F E] [Field N] [NumberField N]
    [IsGalois ℚ N] [Algebra F N] [Algebra E N] [IsScalarTower F E N] {σ : N ≃ₐ[ℚ] N}
    {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ∈ frobeniusPrimeSet ℚ N (ConjClasses.mk σ))
    (hsplit : ((span {((absNorm v.asIdeal : ℕ) : ℤ)}).primesOver (𝓞 F)).ncard =
      Module.finrank ℚ F)
    (Q : Ideal (𝓞 E)) [Q.IsPrime] [Q.LiesOver (span {((absNorm v.asIdeal : ℕ) : ℤ)})]
    {τ : E ≃ₐ[F] E} (hτ : IsArithFrobAt (𝓞 F) τ Q) :
    Q.inertia (E ≃ₐ[F] E) = ⊥ ∧ ∃ (γ : N ≃ₐ[ℚ] N) (ψ : N ≃ₐ[F] N),
      ψ.restrictScalars ℚ = γ * σ * γ⁻¹ ∧ ψ.restrictNormal E = τ := by
  have : NumberField E := NumberField.of_tower F N E
  have hv' := Rat.HeightOneSpectrum.prime_absNorm_asIdeal v
  have : Fact (absNorm v.asIdeal).Prime := ⟨hv'⟩
  have : IsGalois F N := IsGalois.tower_top_of_isGalois ℚ F N
  obtain ⟨𝔔, h𝔔⟩ : (Q.primesOver (𝓞 N)).Nonempty := Set.nonempty_coe_sort.mp inferInstance
  have := h𝔔.1
  have := h𝔔.2
  have : 𝔔.LiesOver (span {((absNorm v.asIdeal : ℕ) : ℤ)}) := LiesOver.trans 𝔔 Q _
  have := Rat.HeightOneSpectrum.liesOver_of_liesOver_span_absNorm v 𝔔
  have hur := isUnramifiedAt_of_mem_frobeniusPrimeSet hv 𝔔
  obtain ⟨γ, hγ⟩ := exists_isArithFrobAt_conj_of_mem_frobeniusPrimeSet_mk hv 𝔔
  -- A Frobenius element `ψ` of `N / F` at `𝔔` is the conjugate `γ σ γ⁻¹`: residue degree one
  -- makes it a Frobenius over `ℤ`, and `𝔔` is unramified.
  obtain ⟨ψ, hψ⟩ := NumberField.exists_isArithFrobAt F 𝔔
    (ne_bot_of_liesOver_of_ne_bot (p := span {((absNorm v.asIdeal : ℕ) : ℤ)})
      (by simpa using hv'.ne_zero) 𝔔)
  have hψℤ := isArithFrobAt_int_of_absNorm_eq (𝔔.under (𝓞 F))
    (absNorm_eq_of_ncard_primesOver_eq_finrank _ hsplit) 𝔔 hψ
  have heq : ψ.restrictScalars ℚ = γ * σ * γ⁻¹ := by
    have := hψℤ.mul_inv_mem_inertia ((isArithFrobAt_ringOfIntegers_rat_iff _ 𝔔).mp hγ)
    rwa [(isUnramifiedAt_iff_inertia_eq_bot (K := ℚ) 𝔔).mp hur, Subgroup.mem_bot,
      mul_inv_eq_one] at this
  -- `Q` is unramified over `F`, so `τ` is the restriction of `ψ` and inertia is trivial.
  have : Algebra.IsUnramifiedAt (𝓞 F) 𝔔 := Algebra.IsUnramifiedAt.of_restrictScalars (𝓞 ℚ) 𝔔
  have : Algebra.IsUnramifiedAt (𝓞 F) Q := Algebra.IsUnramifiedAt.of_liesOver (𝓞 F) Q 𝔔
  have hbot := (isUnramifiedAt_iff_inertia_eq_bot (K := F) Q).mp inferInstance
  have hres : IsArithFrobAt (𝓞 F) (ψ.restrictNormal E) Q := by
    rw [𝔔.over_def Q]
    exact hψ.restrictNormal
  have hτψ : τ = ψ.restrictNormal E := by
    have := hτ.mul_inv_mem_inertia hres
    rwa [hbot, Subgroup.mem_bot, mul_inv_eq_one] at this
  exact ⟨hbot, γ, ψ, heq, hτψ.symm⟩

open scoped Pointwise in
/-- **Frobenius elements along a Frobenius fibre above a completely split prime.** Let `N / ℚ` be
a finite Galois extension containing a Galois extension `E / F` of number fields, let `σ` be an
arithmetic Frobenius element at a prime `Q₀` of `𝓞 N` above a rational prime `p` that splits
completely in `F`, and let `v` be a prime in the Frobenius fibre of `σ`. At every prime `Q` of
`𝓞 E` above `v` the inertia group of `E / F` is trivial, and every arithmetic Frobenius element of
`Gal(E/F)` at `Q` is an arithmetic Frobenius element at a prime of `𝓞 E` above `p`, namely the
prime below a conjugate of `Q₀`. Local conditions on Frobenius elements above `p` thus pass to
every prime of the Frobenius fibre. -/
theorem inertia_eq_bot_and_exists_isArithFrobAt_of_mem_frobeniusPrimeSet {F E N : Type*}
    [Field F] [NumberField F] [Field E] [Algebra F E] [IsGalois F E] [Field N] [NumberField N]
    [IsGalois ℚ N] [Algebra F N] [Algebra E N] [IsScalarTower F E N] (p : ℕ) [Fact p.Prime]
    (hp : ((span {(p : ℤ)}).primesOver (𝓞 F)).ncard = Module.finrank ℚ F)
    (Q₀ : Ideal (𝓞 N)) [Q₀.IsPrime] [Q₀.LiesOver (span {(p : ℤ)})] {σ : N ≃ₐ[ℚ] N}
    (hσ : IsArithFrobAt ℤ σ Q₀) {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∈ frobeniusPrimeSet ℚ N (ConjClasses.mk σ)) (Q : Ideal (𝓞 E))
    [Q.IsPrime] [Q.LiesOver (span {((absNorm v.asIdeal : ℕ) : ℤ)})] {τ : E ≃ₐ[F] E}
    (hτ : IsArithFrobAt (𝓞 F) τ Q) :
    Q.inertia (E ≃ₐ[F] E) = ⊥ ∧
      ∃ γ : N ≃ₐ[ℚ] N, IsArithFrobAt (𝓞 F) τ ((γ • Q₀).under (𝓞 E)) := by
  obtain ⟨hbot, γ, ψ, heq, rfl⟩ :=
    inertia_eq_bot_and_exists_restrictNormal_eq_of_mem_frobeniusPrimeSet hv
      (ncard_primesOver_eq_finrank_of_mem_frobeniusPrimeSet p hp Q₀ hσ hv) Q hτ
  -- Read over `F`, `ψ` is a Frobenius element at `γ • Q₀`, a prime above `p`.
  have hψF : IsArithFrobAt (𝓞 F) ψ (γ • Q₀) :=
    isArithFrobAt_of_isArithFrobAt_int_of_absNorm_eq ((γ • Q₀).under (𝓞 F))
      (absNorm_eq_of_ncard_primesOver_eq_finrank _ hp) (γ • Q₀) (heq ▸ hσ.conj γ)
  exact ⟨hbot, γ, hψF.restrictNormal⟩

/-- A prime in a Frobenius fibre splits completely in an intermediate field exactly when
every member of its Frobenius class fixes that field pointwise. -/
theorem ncard_primesOver_eq_finrank_iff_carrier_subset_fixingSubgroup_of_mem_frobeniusPrimeSet
    {E : IntermediateField K L} {v : HeightOneSpectrum (𝓞 K)} {C : ConjClasses (L ≃ₐ[K] L)}
    (hv : v ∈ frobeniusPrimeSet K L C) :
    (v.asIdeal.primesOver (𝓞 E)).ncard = Module.finrank K E ↔ C.carrier ⊆ E.fixingSubgroup := by
  rw [Ideal.ncard_primesOver_eq_finrank_iff_forall_stabilizer_le]
  constructor
  · intro h σ hσ
    obtain ⟨Q, hQ⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk
      ((ConjClasses.mem_carrier_iff_mk_eq.mp hσ).symm ▸ hv)
    exact h Q.val Q.property hQ.mem_stabilizer
  · obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
    intro h Q hQ
    have := hQ.1
    have := hQ.2
    have := isUnramifiedAt_of_mem_frobeniusPrimeSet hv Q
    obtain ⟨γ, hγ⟩ := exists_isArithFrobAt_conj_of_mem_frobeniusPrimeSet_mk hv Q
    rw [← Ideal.zpowers_eq_stabilizer_of_isArithFrobAt Q hγ, Subgroup.zpowers_le]
    exact h (isConj_iff.mpr ⟨γ, rfl⟩)

end Chebotarev

end NumberField
