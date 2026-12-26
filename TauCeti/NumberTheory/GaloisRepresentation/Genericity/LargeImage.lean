/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import TauCeti.NumberTheory.GaloisRepresentation.Genericity.DecomposedGeneric
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.FieldTheory.Galois.FiniteLevel
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.TraceCount
import TauCeti.LinearAlgebra.SpecialLinearGroup
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Chebotarev.PrimesCongruent
import TauCeti.NumberTheory.Chebotarev.SplitsCompletely
import TauCeti.NumberTheory.GaloisRepresentation.Genericity.Restriction
import TauCeti.NumberTheory.NumberField.SplittingField
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Two-dimensional representations with large image are decomposed generic

Let `K` be a number field that is Galois over `ℚ`, of degree `d`, and let
`r : Gal(L/K) →* GL₂(k)`, with `L / K` Galois, possibly infinite, be a representation with open
kernel over a finite field `k` with `q ≥ 4` elements whose image contains `SL₂(k)`. If `2 d < q`,
then `r` is decomposed generic (`MonoidHom.IsDecomposedGeneric`). More precisely, for every finite
abelian extension `F / K` infinitely many decomposed generic primes for `r` split completely in
`F`. So the restriction of `r` to `F`, read on `Gal(M/F)` for a Galois extension `M / K` containing
`L` and `F`, is decomposed generic as well. That restriction is also absolutely irreducible
(`MonoidHom.isAbsolutelyIrreducible_ofGL_comp_restrictNormalHom_comp_restrictScalarsHom`). No
condition on the determinant of `r` is needed.

The proof follows Lemma 8.2 of the preprint on the modularity of elliptic curves over imaginary
quadratic fields cited below. As the kernel of `r` is open, `r` factors through a finite Galois
subextension of `L / K`, so that `L / K` may be taken finite. Let `N / ℚ` be a finite Galois
extension containing `L`, `F` and a primitive `ℓ`-th root of unity, where `ℓ` is the characteristic
of `k`, and let `Γ` be the commutator subgroup of `Gal(N/K)`.

* Since `K / ℚ` is Galois, `Gal(N/K)` is normal of index `d` in `Gal(N/ℚ)`. Conjugation by the
  `d` coset representatives followed by `r` gives `d` maps from `Γ` onto `SL₂(k)`, which is
  perfect, and counting the elements of trace `±2` produces `τ ∈ Γ` all of whose conjugates under
  `Gal(N/ℚ)` lie in `Γ` and have distinct eigenvalues under `r`
  (`TauCeti.exists_mem_commutator_forall_exists_separable_charpoly`).
* `Γ` fixes every abelian extension of `K` in `N`, in particular `F` and the `ℓ`-th roots of
  unity. So a prime `p ≠ ℓ` in the Frobenius fibre of `τ`, of which there are infinitely many by
  the Chebotarev density theorem, splits completely in `F` and in `K`, and `p ≡ 1 mod ℓ`.
* The Frobenius elements of `L / K` above `p` are restrictions of conjugates of `τ`
  (`NumberField.Chebotarev.inertia_eq_bot_and_exists_restrictNormal_eq_of_mem_frobeniusPrimeSet`),
  so they have distinct eigenvalues. As `p = 1` in `k`, this is genericity at `p`
  (`Matrix.isGenericAt_one_iff`).

## Main results

* `isDecomposedGenericPrime_absNorm_and_ncard_primesOver_eq_finrank_of_mem_frobeniusPrimeSet`
  (in `MonoidHom`): if every conjugate of `τ ∈ Gal(N/K)` under `Gal(N/ℚ)` is an element of the
  commutator subgroup of `Gal(N/K)` at which `r` has distinct eigenvalues, the primes of the
  Frobenius fibre of `τ`, except the characteristic of `k`, are decomposed generic for `r` and
  split completely in a given abelian extension of `K` inside `N`.
* `infinite_setOf_isDecomposedGenericPrime_and_ncard_primesOver_eq_finrank_of_range_toGL_le`
  (in `MonoidHom`): infinitely many decomposed generic primes for `r` split completely in a given
  finite abelian extension `F / K`.
* `MonoidHom.isDecomposedGeneric_of_range_toGL_le`: `r` is decomposed generic.
* `MonoidHom.isDecomposedGeneric_comp_restrictScalarsHom_of_range_toGL_le`: the restriction of `r`
  to a finite abelian extension `F / K` contained in `L` is decomposed generic.
* `MonoidHom.isDecomposedGeneric_comp_restrictNormalHom_comp_restrictScalarsHom_of_range_toGL_le`:
  the restriction of `r` to a finite abelian extension `F / K`, read on `Gal(M/F)`, is decomposed
  generic.
* `isDecomposedGeneric_unitsMap_toMatrixAlgEquiv_comp_of_range_toGeneralLinearGroup_le` (in
  `MonoidHom`): the same for an action on a plane `V`, read as matrices in any basis of `V`.

## References

* OpenAI, *Modularity of elliptic curves over imaginary quadratic fields*, preprint
  (4 October 2026), Lemma 8.2.
* P. B. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. V. Le Hung, J. Newton, P. Scholze,
  R. Taylor, J. A. Thorne, *Potential automorphy over CM fields*, Ann. of Math. 197 (2023),
  Definition 4.3.1.
-/

public section

open Ideal Matrix Module NumberField
open scoped Pointwise

namespace MonoidHom

section Frobenius

variable {K L F N k n : Type*} [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L]
  [Field F] [NumberField F] [Algebra K F] [IsAbelianGalois K F] [Field N] [NumberField N]
  [IsGalois ℚ N] [Algebra K N] [Algebra L N] [Algebra F N] [IsScalarTower K L N]
  [IsScalarTower K F N] [Field k] [Fintype n] [DecidableEq n] {r : Gal(L/K) →* GL n k}

variable (F) in
/-- **Decomposed generic primes from a regular element of the commutator subgroup.** Let `N / ℚ` be
a finite Galois extension containing `L`, an abelian extension `F` of `K`, and a primitive `ℓ`-th
root of unity, where `ℓ > 0` is the characteristic of `k`. Suppose that every conjugate of
`τ ∈ Gal(N/K)` under `Gal(N/ℚ)` is an element `ψ` of the commutator subgroup of `Gal(N/K)`, read
over `ℚ`, such that `r` has distinct eigenvalues at the restriction of `ψ` to `L`. Then the norm
`p` of every prime in the Frobenius fibre of `τ` over `ℚ`, unless `p = ℓ`, is decomposed generic
for `r` and splits completely in `F`. -/
theorem isDecomposedGenericPrime_absNorm_and_ncard_primesOver_eq_finrank_of_mem_frobeniusPrimeSet
    (hk : ringChar k ≠ 0) {ζ : N} (hζ : IsPrimitiveRoot ζ (ringChar k)) {τ : Gal(N/K)}
    (hτ : ∀ γ : Gal(N/ℚ), ∃ ψ ∈ commutator Gal(N/K),
      ψ.restrictScalars ℚ = γ * τ.restrictScalars ℚ * γ⁻¹ ∧
        (r (ψ.restrictNormal L) : Matrix n n k).charpoly.Separable)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∈ Chebotarev.frobeniusPrimeSet ℚ N (ConjClasses.mk (τ.restrictScalars ℚ)))
    (hvk : absNorm v.asIdeal ≠ ringChar k) :
    r.IsDecomposedGenericPrime (absNorm v.asIdeal) ∧
      ((span {((absNorm v.asIdeal : ℕ) : ℤ)}).primesOver (𝓞 F)).ncard = finrank ℚ F := by
  have hℓ : (ringChar k).Prime := CharP.char_prime_of_ne_zero k hk
  have : NeZero (ringChar k) := ⟨hk⟩
  set p := absNorm v.asIdeal
  have hp : p.Prime := Rat.HeightOneSpectrum.prime_absNorm_asIdeal v
  have : Fact p.Prime := ⟨hp⟩
  -- The commutator subgroup fixes the abelian extensions `F` and `K(ζ)` of `K`.
  have hfix {ψ : Gal(N/K)} (hψ : ψ ∈ commutator Gal(N/K)) :
      (∀ x : F, ψ (algebraMap F N x) = algebraMap F N x) ∧ ψ ζ = ζ :=
    ⟨(AlgEquiv.restrictNormal_eq_one_iff_algebraMap K F N ψ).mp <|
        (AlgEquiv.restrictNormalHom_apply_eq_restrictNormal K F N ψ).symm.trans <|
          mem_ker.mp (Group.Abelianization.commutator_le_ker (AlgEquiv.restrictNormalHom F) hψ),
      (hζ.autToPow_eq_one_iff ψ).mp <|
        mem_ker.mp (Group.Abelianization.commutator_le_ker (hζ.autToPow K) hψ)⟩
  -- So the conjugates of `τ` fix `K` and `F`, and `p` splits completely in both.
  have hconj (E : IntermediateField ℚ N) (hE : ∀ ψ ∈ commutator Gal(N/K), ∀ x ∈ E, ψ x = x)
      (γ : Gal(N/ℚ)) : γ * τ.restrictScalars ℚ * γ⁻¹ ∈ E.fixingSubgroup := by
    obtain ⟨ψ, hψ, heq, -⟩ := hτ γ
    rw [← heq, IntermediateField.mem_fixingSubgroup_iff]
    exact hE ψ hψ
  have hsplitK : ((span {(p : ℤ)}).primesOver (𝓞 K)).ncard = finrank ℚ K :=
    Chebotarev.ncard_primesOver_eq_finrank_of_forall_conj_mem_fixingSubgroup
      (hconj _ fun ψ _ _ ⟨x, hx⟩ ↦ hx ▸ by simp) hv
  have hsplitF : ((span {(p : ℤ)}).primesOver (𝓞 F)).ncard = finrank ℚ F :=
    Chebotarev.ncard_primesOver_eq_finrank_of_forall_conj_mem_fixingSubgroup
      (hconj _ fun ψ hψ _ ⟨x, hx⟩ ↦ hx ▸ by simpa using (hfix hψ).1 x) hv
  -- `τ`, the conjugate of `τ` by `1`, fixes `ζ`, so `p ≡ 1 mod ℓ`.
  have hp1 : (p : k) = 1 := by
    obtain ⟨ψ, hψ, heq, -⟩ := hτ 1
    obtain rfl : ψ = τ := AlgEquiv.restrictScalars_injective ℚ (by simpa using heq)
    have hm : (ringChar k : 𝓞 ℚ) ∉ v.asIdeal :=
      fun h ↦ hvk (Rat.HeightOneSpectrum.absNorm_asIdeal_eq_of_natCast_mem hℓ h)
    have h := Chebotarev.natCast_absNorm_eq_one_of_mem_frobeniusPrimeSet hζ
      (by simpa using (hfix hψ).2) hv hm
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at h
    exact ((CharP.natCast_eq_natCast k (ringChar k)).mpr h).trans Nat.cast_one
  refine ⟨isDecomposedGenericPrime_iff.mpr ⟨hp, by simp [hp1], hsplitK, fun Q _ _ σ hσ ↦ ?_⟩,
    hsplitF⟩
  -- A Frobenius element of `L / K` above `p` is the restriction of a conjugate of `τ`.
  obtain ⟨hbot, γ, ψ', heq', rfl⟩ :=
    Chebotarev.inertia_eq_bot_and_exists_restrictNormal_eq_of_mem_frobeniusPrimeSet hv hsplitK Q hσ
  obtain ⟨ψ, -, heq, hsep⟩ := hτ γ
  obtain rfl : ψ' = ψ := AlgEquiv.restrictScalars_injective ℚ (heq'.trans heq.symm)
  rw [isGenericAt_iff, hp1, isGenericAt_one_iff]
  exact ⟨hbot ▸ bot_le, hsep⟩

end Frobenius

section DecomposedGeneric

variable {K L k : Type*} [Field K] [NumberField K] [IsGalois ℚ K] [Field L] [Algebra K L]
  [IsGalois K L] [Field k] {r : Gal(L/K) →* GL (Fin 2) k}

/-- The case of a finite extension `L / K` of
`infinite_setOf_isDecomposedGenericPrime_and_ncard_primesOver_eq_finrank_of_range_toGL_le`. -/
private theorem infinite_setOf_isDecomposedGenericPrime_and_ncard_primesOver_eq_finrank_of_finite
    [NumberField L] (F : Type*) [Field F] [NumberField F] [Algebra K F] [IsAbelianGalois K F]
    (hr : SpecialLinearGroup.toGL.range ≤ r.range) (hk4 : 4 ≤ Nat.card k)
    (hk : 2 * finrank ℚ K < Nat.card k) :
    {p | r.IsDecomposedGenericPrime p ∧
      ((span {(p : ℤ)}).primesOver (𝓞 F)).ncard = finrank ℚ F}.Infinite := by
  have : Finite k := Nat.finite_of_card_ne_zero (by omega)
  have hk0 : ringChar k ≠ 0 := CharP.ringChar_ne_zero_of_finite k
  have : NeZero (ringChar k) := ⟨hk0⟩
  -- A compositum `M` of `L` and `F` over `K`, and a finite Galois extension `N / ℚ` containing `M`
  -- and a primitive `ℓ`-th root of unity.
  let f : L →ₐ[K] AlgebraicClosure L := IsScalarTower.toAlgHom K L _
  let g : F →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let M := f.fieldRange ⊔ g.fieldRange
  have : Module.Finite K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have : Module.Finite K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have : Module.Finite K f.fieldRange := Module.Finite.equiv f.equivFieldRange.toLinearEquiv
  have : Module.Finite K g.fieldRange := Module.Finite.equiv g.equivFieldRange.toLinearEquiv
  have : NumberField M := NumberField.of_module_finite K M
  obtain ⟨N, _, _, _, i, ζ, hζ⟩ := exists_isGalois_algHom_isPrimitiveRoot M (ringChar k)
  let _ : Algebra M N := i.toRingHom.toAlgebra
  let _ : Algebra K N := ((algebraMap M N).comp (algebraMap K M)).toAlgebra
  have : IsScalarTower K M N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let fN : L →ₐ[K] N := (IsScalarTower.toAlgHom K M N).comp
    ((IntermediateField.inclusion le_sup_left).comp f.equivFieldRange.toAlgHom)
  let gN : F →ₐ[K] N := (IsScalarTower.toAlgHom K M N).comp
    ((IntermediateField.inclusion le_sup_right).comp g.equivFieldRange.toAlgHom)
  let _ : Algebra L N := fN.toRingHom.toAlgebra
  let _ : Algebra F N := gN.toRingHom.toAlgebra
  have : IsScalarTower K L N := IsScalarTower.of_algHom fN
  have : IsScalarTower K F N := IsScalarTower.of_algHom gN
  have : IsGalois K N := IsGalois.tower_top_of_isGalois ℚ K N
  -- Some `τ` in the commutator subgroup of `Gal(N/K)` has all its conjugates under `Gal(N/ℚ)`
  -- coming from elements of that subgroup with distinct eigenvalues.
  have : (AlgEquiv.restrictScalarsHom ℚ : Gal(N/K) →* Gal(N/ℚ)).range.Normal := by
    rw [AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom]
    infer_instance
  have hρ : SpecialLinearGroup.toGL.range ≤
      (r.comp (AlgEquiv.restrictNormalHom L : Gal(N/K) →* Gal(L/K))).range := by
    rwa [range_comp_of_surjective _ _ (AlgEquiv.restrictNormalHom_surjective N)]
  obtain ⟨τ, -, hτ⟩ := TauCeti.exists_mem_commutator_forall_exists_separable_charpoly
    (AlgEquiv.restrictScalarsHom_injective ℚ) hρ hk4
    (by rwa [AlgEquiv.index_range_restrictScalarsHom])
  simp only [comp_apply, AlgEquiv.restrictScalarsHom_apply,
    AlgEquiv.restrictNormalHom_apply_eq_restrictNormal] at hτ
  -- By the Chebotarev density theorem, the Frobenius fibre of `τ` has infinitely many primes of
  -- norm `≠ ℓ`.
  refine (Chebotarev.infinite_image_absNorm_frobeniusPrimeSet_sdiff
    (ConjClasses.mk (τ.restrictScalars ℚ)) (Set.finite_singleton (ringChar k))).mono ?_
  rintro _ ⟨⟨v, hv, rfl⟩, hvk⟩
  exact isDecomposedGenericPrime_absNorm_and_ncard_primesOver_eq_finrank_of_mem_frobeniusPrimeSet
    F hk0 hζ hτ hv hvk

/-- **Infinitely many decomposed generic primes splitting in a given abelian extension.** Let `K`
be a number field Galois over `ℚ`, and let `r : Gal(L/K) →* GL₂(k)`, with `L / K` Galois, possibly
infinite, be continuous, that is, with open kernel, and have image containing `SL₂(k)`, where `k`
has `q ≥ 4` elements and `2 [K : ℚ] < q`. For every finite abelian extension `F / K`, infinitely
many rational primes are decomposed generic for `r` and split completely in `F`. -/
theorem infinite_setOf_isDecomposedGenericPrime_and_ncard_primesOver_eq_finrank_of_range_toGL_le
    (F : Type*) [Field F] [NumberField F] [Algebra K F] [IsAbelianGalois K F]
    (ho : IsOpen (r.ker : Set Gal(L/K))) (hr : SpecialLinearGroup.toGL.range ≤ r.range)
    (hk4 : 4 ≤ Nat.card k) (hk : 2 * finrank ℚ K < Nat.card k) :
    {p | r.IsDecomposedGenericPrime p ∧
      ((span {(p : ℤ)}).primesOver (𝓞 F)).ncard = finrank ℚ F}.Infinite := by
  -- `r` factors through `Gal(M/K)` for a finite Galois subextension `M / K` of `L / K`.
  obtain ⟨M, hM⟩ := TauCeti.exists_ker_restrictNormalHom_subset (ho.mem_nhds r.ker.one_mem)
  have hsurj : Function.Surjective (AlgEquiv.restrictNormalHom M : Gal(L/K) →* Gal(M/K)) :=
    AlgEquiv.restrictNormalHom_surjective L
  obtain ⟨r, rfl⟩ : ∃ r₀ : Gal(M/K) →* GL (Fin 2) k, r₀.comp (AlgEquiv.restrictNormalHom M) = r :=
    ⟨liftOfSurjective _ hsurj ⟨r, hM⟩, liftOfRightInverse_comp _ _ _ _⟩
  have : NumberField M := NumberField.of_module_finite K M
  simpa only [isDecomposedGenericPrime_comp_restrictNormalHom_iff] using
    infinite_setOf_isDecomposedGenericPrime_and_ncard_primesOver_eq_finrank_of_finite F
      (range_comp_of_surjective r _ hsurj ▸ hr) hk4 hk

/-- **Two-dimensional representations with large image are decomposed generic.** Let `K` be a
number field Galois over `ℚ`, and let `r : Gal(L/K) →* GL₂(k)`, with `L / K` Galois, possibly
infinite, have open kernel and image containing `SL₂(k)`, where `k` has `q ≥ 4` elements and
`2 [K : ℚ] < q`. Then `r` is decomposed generic. -/
theorem isDecomposedGeneric_of_range_toGL_le (ho : IsOpen (r.ker : Set Gal(L/K)))
    (hr : SpecialLinearGroup.toGL.range ≤ r.range) (hk4 : 4 ≤ Nat.card k)
    (hk : 2 * finrank ℚ K < Nat.card k) : r.IsDecomposedGeneric :=
  have ⟨p, hp, _⟩ :=
    (infinite_setOf_isDecomposedGenericPrime_and_ncard_primesOver_eq_finrank_of_range_toGL_le K ho
      hr hk4 hk).nonempty
  isDecomposedGeneric_iff.mpr ⟨p, hp⟩

/-- **Decomposed genericity on an abelian extension.** Let `K` be a number field Galois over `ℚ`,
and let `r : Gal(L/K) →* GL₂(k)`, with `L / K` Galois, possibly infinite, have open kernel and
image containing `SL₂(k)`, where `k` has `q ≥ 4` elements and `2 [K : ℚ] < q`. For a finite abelian
extension `F / K` contained in `L`, the restriction of `r` to `Gal(L/F)` is decomposed generic. -/
theorem isDecomposedGeneric_comp_restrictScalarsHom_of_range_toGL_le {F : Type*} [Field F]
    [NumberField F] [Algebra K F] [IsAbelianGalois K F] [Algebra F L] [IsScalarTower K F L]
    (ho : IsOpen (r.ker : Set Gal(L/K))) (hr : SpecialLinearGroup.toGL.range ≤ r.range)
    (hk4 : 4 ≤ Nat.card k) (hk : 2 * finrank ℚ K < Nat.card k) :
    (r.comp (AlgEquiv.restrictScalarsHom K : Gal(L/F) →* Gal(L/K))).IsDecomposedGeneric :=
  have ⟨p, hp, hsplit⟩ :=
    (infinite_setOf_isDecomposedGenericPrime_and_ncard_primesOver_eq_finrank_of_range_toGL_le F ho
      hr hk4 hk).nonempty
  isDecomposedGeneric_iff.mpr ⟨p, hp.comp_restrictScalarsHom hsplit⟩

/-- **Decomposed genericity on an abelian extension, by inflation.** Let `K` be a number field
Galois over `ℚ`, and let `r : Gal(L/K) →* GL₂(k)` have open kernel and image containing `SL₂(k)`,
where `k` has `q ≥ 4` elements and `2 [K : ℚ] < q`. For a finite abelian extension `F / K` and a
Galois extension `M / K`, possibly infinite, containing `L` and `F`, the restriction of `r` to `F`,
read on `Gal(M/F)`, is decomposed generic. -/
theorem isDecomposedGeneric_comp_restrictNormalHom_comp_restrictScalarsHom_of_range_toGL_le
    {F M : Type*} [Field F] [NumberField F] [Algebra K F] [IsAbelianGalois K F] [Field M]
    [Algebra K M] [Algebra L M] [Algebra F M] [IsScalarTower K L M] [IsScalarTower K F M]
    [IsGalois K M] (ho : IsOpen (r.ker : Set Gal(L/K)))
    (hr : SpecialLinearGroup.toGL.range ≤ r.range) (hk4 : 4 ≤ Nat.card k)
    (hk : 2 * finrank ℚ K < Nat.card k) :
    ((r.comp (AlgEquiv.restrictNormalHom L)).comp
      (AlgEquiv.restrictScalarsHom K : Gal(M/F) →* Gal(M/K))).IsDecomposedGeneric :=
  have ⟨p, hp, hsplit⟩ :=
    (infinite_setOf_isDecomposedGenericPrime_and_ncard_primesOver_eq_finrank_of_range_toGL_le F ho
      hr hk4 hk).nonempty
  isDecomposedGeneric_iff.mpr ⟨p, hp.comp_restrictNormalHom_comp_restrictScalarsHom hsplit⟩

/-- **Decomposed genericity on an abelian extension, on a plane.** Let `K` be a number field Galois
over `ℚ`, let `V` be a plane over a field `k` with `q ≥ 4` elements, `2 [K : ℚ] < q`, and let
`ρ : Gal(L/K) →* GL(V)`, with `L / K` Galois, possibly infinite, have open kernel and image
containing `SL(V)`. For a finite abelian extension `F / K` contained in `L`, the matrices in any
basis of `V` of the restriction of `ρ` to `Gal(L/F)` are decomposed generic. -/
theorem isDecomposedGeneric_unitsMap_toMatrixAlgEquiv_comp_of_range_toGeneralLinearGroup_le
    {F V : Type*} [Field F] [NumberField F] [Algebra K F] [IsAbelianGalois K F] [Algebra F L]
    [IsScalarTower K F L] [AddCommGroup V] [Module k V] (b : Basis (Fin 2) k V)
    {ρ : Gal(L/K) →* LinearMap.GeneralLinearGroup k V} (ho : IsOpen (ρ.ker : Set Gal(L/K)))
    (hρ : (_root_.SpecialLinearGroup.toGeneralLinearGroup (R := k) (V := V)).range ≤ ρ.range)
    (hk4 : 4 ≤ Nat.card k) (hk : 2 * finrank ℚ K < Nat.card k) :
    ((Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp
      (ρ.comp (AlgEquiv.restrictScalarsHom K : Gal(L/F) →* Gal(L/K)))).IsDecomposedGeneric := by
  refine isDecomposedGeneric_comp_restrictScalarsHom_of_range_toGL_le
    (r := (Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp ρ) ?_
    ((SpecialLinearGroup.range_toGL_le_range_unitsMap_toMatrixAlgEquiv_comp_iff b ρ).2 hρ) hk4 hk
  rwa [ker_comp_of_injective _ _ (Units.map_injective (LinearMap.toMatrixAlgEquiv b).injective)]

end DecomposedGeneric

end MonoidHom
