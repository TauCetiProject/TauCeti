/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.GroupTheory.IsPerfect
public import TauCeti.NumberTheory.GaloisRepresentation.Genericity.DecomposedGeneric
public import TauCeti.RepresentationTheory.Irreducible.Absolute.OfGL
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.TraceCount
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Chebotarev.PrimesCongruent
import TauCeti.NumberTheory.Chebotarev.SplitsCompletely
import TauCeti.NumberTheory.GaloisRepresentation.Genericity.Restriction
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.NumberTheory.NumberField.SplittingField
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Two-dimensional representations with large image are decomposed generic

Let `K` be a number field that is Galois over `ℚ`, of degree `d`, and let
`r : Gal(L/K) →* GL₂(k)` be a representation over a finite field `k` with `q ≥ 4` elements whose
image contains `SL₂(k)`. If `2 d < q`, then `r` is decomposed generic
(`MonoidHom.IsDecomposedGeneric`). More precisely, for every abelian extension `F / K` some
decomposed generic prime for `r` splits completely in `F`, so the restriction of `r` to the
absolute Galois group of `F` is decomposed generic as well. That restriction still has image
containing `SL₂(k)`, and is therefore absolutely irreducible. No condition on the determinant of
`r` is needed.

The proof follows Lemma 8.2 of the preprint on the modularity of elliptic curves over imaginary
quadratic fields cited below. Let `N / ℚ` be a finite Galois extension containing `L`, `F` and a
primitive `ℓ`-th root of unity, where `ℓ` is the characteristic of `k`, and let `Γ` be the
commutator subgroup of `Gal(N/K)`.

* Since `K / ℚ` is Galois, `Gal(N/K)` is normal of index `d` in `Gal(N/ℚ)`. Conjugation by the
  `d` coset representatives followed by `r` gives `d` maps from `Γ` onto `SL₂(k)`, which is
  perfect, and counting the elements of trace `±2` produces `τ ∈ Γ` all of whose conjugates under
  `Gal(N/ℚ)` lie in `Γ` and have distinct eigenvalues under `r`
  (`TauCeti.exists_mem_commutator_forall_exists_separable_charpoly`).
* `Γ` fixes every abelian extension of `K` in `N`, in particular `F` and the `ℓ`-th roots of
  unity. So a prime `p ≠ ℓ` in the Frobenius fibre of `τ`, which exists by the Chebotarev density
  theorem, splits completely in `F` and in `K`, and `p ≡ 1 mod ℓ`.
* The Frobenius elements of `L / K` above `p` are restrictions of conjugates of `τ`
  (`NumberField.Chebotarev.inertia_eq_bot_and_exists_restrictNormal_eq_of_mem_frobeniusPrimeSet`),
  so they have distinct eigenvalues. As `p = 1` in `k`, this is genericity at `p`
  (`Matrix.isGenericAt_one_iff`).

## Main results

* `isDecomposedGenericPrime_absNorm_and_ncard_primesOver_eq_finrank_of_mem_frobeniusPrimeSet`
  (in `MonoidHom`): if every conjugate of `τ ∈ Gal(N/K)` under `Gal(N/ℚ)` is a commutator at which
  `r` has distinct eigenvalues, the primes of the Frobenius fibre of `τ`, except the characteristic
  of `k`, are decomposed generic for `r` and split completely in a given abelian extension of `K`
  inside `N`.
* `MonoidHom.exists_isDecomposedGenericPrime_and_ncard_primesOver_eq_finrank_of_range_toGL_le`:
  some decomposed generic prime for `r` splits completely in a given abelian extension `F / K`.
* `MonoidHom.isDecomposedGeneric_of_range_toGL_le`: `r` is decomposed generic.
* `MonoidHom.isDecomposedGeneric_comp_restrictNormalHom_comp_restrictScalarsHom_of_range_toGL_le`:
  the restriction of `r` to an abelian extension `F / K`, read on `Gal(M/F)`, is decomposed
  generic.
* `MonoidHom.le_range_comp_restrictNormalHom_comp_restrictScalarsHom`: a perfect subgroup of the
  image of a representation of `Gal(L/K)` lies in the image of its restriction to an abelian
  extension of `K`.
* `MonoidHom.isAbsolutelyIrreducible_ofGL_comp_restrictNormalHom_comp_restrictScalarsHom`: if the
  image of `r : Gal(L/K) →* GL_n(k)` contains `SL_n(k)` and `SL_n(k)` is perfect, the restriction
  of `r` to an abelian extension of `K` is absolutely irreducible.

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

section Abelian

variable {K L F M G : Type*} [Field K] [Field L] [Field F] [Field M] [Algebra K L] [Algebra K F]
  [Algebra K M] [Algebra L M] [Algebra F M] [IsScalarTower K L M] [IsScalarTower K F M]
  [Normal K L] [IsAbelianGalois K F] [Normal K M]

/-- **The image stays large on an abelian extension.** Let `M / K` be a normal extension
containing a normal extension `L` and an abelian extension `F` of `K`. A perfect subgroup of the
image of `r : Gal(L/K) →* G` lies in the image of the restriction of `r` to `F`, read on
`Gal(M/F)`: the commutator subgroup of `Gal(M/K)` fixes `F`, and its image under `r` contains
every perfect subgroup of the image of `r`. -/
theorem le_range_comp_restrictNormalHom_comp_restrictScalarsHom [Group G] {r : Gal(L/K) →* G}
    {P : Subgroup G} [Group.IsPerfect P] (h : P ≤ r.range) :
    P ≤ ((r.comp (AlgEquiv.restrictNormalHom L)).comp
      (AlgEquiv.restrictScalarsHom K : Gal(M/F) →* Gal(M/K))).range := by
  set f := r.comp (AlgEquiv.restrictNormalHom L : Gal(M/K) →* Gal(L/K))
  have hle : P ≤ (⊤ : Subgroup Gal(M/K)).map f := by
    rwa [← range_eq_map, range_comp, range_eq_top_of_surjective _
      (AlgEquiv.restrictNormalHom_surjective M), ← range_eq_map]
  -- The commutator subgroup of `Gal(M/K)` fixes the abelian extension `F`.
  have hcomm : commutator Gal(M/K) ≤
      (AlgEquiv.restrictScalarsHom K : Gal(M/F) →* Gal(M/K)).range := by
    rw [AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom]
    exact Group.Abelianization.commutator_le_ker _
  rw [range_comp]
  calc P = ⁅P, P⁆ := Subgroup.commutator_eq_self.symm
    _ ≤ (commutator Gal(M/K)).map f := Subgroup.commutator_le_map_commutator hle hle
    _ ≤ _ := Subgroup.map_mono hcomm

/-- **Absolute irreducibility on an abelian extension.** If the image of
`r : Gal(L/K) →* GL_n(k)` contains `SL_n(k)`, which is perfect (for instance `k` finite with at
least four elements, `Matrix.SpecialLinearGroup.commutator_eq_top_of_four_le_natCard`), then the
restriction of `r` to an abelian extension `F / K`, read on `Gal(M/F)`, is absolutely
irreducible. -/
theorem isAbsolutelyIrreducible_ofGL_comp_restrictNormalHom_comp_restrictScalarsHom
    {n k : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Field k]
    [Group.IsPerfect (SpecialLinearGroup n k)] {r : Gal(L/K) →* GL n k}
    (h : SpecialLinearGroup.toGL.range ≤ r.range) :
    (Representation.ofGL ((r.comp (AlgEquiv.restrictNormalHom L)).comp
      (AlgEquiv.restrictScalarsHom K : Gal(M/F) →* Gal(M/K)))).IsAbsolutelyIrreducible := by
  have : Group.IsPerfect (SpecialLinearGroup.toGL : SpecialLinearGroup n k →* GL n k).range :=
    Group.IsPerfect.range _
  refine isAbsolutelyIrreducible_ofGL_of_mrange_toGL_le fun _ hx ↦ ?_
  obtain ⟨g, hg⟩ := le_range_comp_restrictNormalHom_comp_restrictScalarsHom (F := F) (M := M) h
    (mem_range.mpr (mem_mrange.mp hx))
  exact ⟨g, hg⟩

end Abelian

section Frobenius

variable {K L F N k n : Type*} [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L]
  [Field F] [NumberField F] [Algebra K F] [IsAbelianGalois K F] [Field N] [NumberField N]
  [IsGalois ℚ N] [Algebra K N] [Algebra L N] [Algebra F N] [IsScalarTower K L N]
  [IsScalarTower K F N] [Field k] [Fintype n] [DecidableEq n] {r : Gal(L/K) →* GL n k}

variable (F) in
/-- **Decomposed generic primes from a regular commutator.** Let `N / ℚ` be a finite Galois
extension containing `L`, an abelian extension `F` of `K`, and a primitive `ℓ`-th root of unity,
where `ℓ > 0` is the characteristic of `k`. Suppose that every conjugate of `τ ∈ Gal(N/K)` under
`Gal(N/ℚ)` is an element `ψ` of the commutator subgroup of `Gal(N/K)`, read over `ℚ`, such that
`r` has distinct eigenvalues at the restriction of `ψ` to `L`. Then the norm `p` of every prime in
the Frobenius fibre of `τ` over `ℚ`, unless `p = ℓ`, is decomposed generic for `r` and splits
completely in `F`. -/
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
  have hℓ : (ringChar k).Prime := (CharP.char_is_prime_or_zero k _).resolve_right hk
  have : NeZero (ringChar k) := ⟨hk⟩
  set p := absNorm v.asIdeal
  have hp : p.Prime := Rat.HeightOneSpectrum.prime_absNorm_asIdeal v
  have : Fact p.Prime := ⟨hp⟩
  -- Commutators fix the abelian extensions `F` and `K(ζ)` of `K`.
  have hfix {ψ : Gal(N/K)} (hψ : ψ ∈ commutator Gal(N/K)) :
      (∀ x : F, ψ (algebraMap F N x) = algebraMap F N x) ∧ ψ ζ = ζ :=
    ⟨(AlgEquiv.restrictNormal_eq_one_iff_algebraMap K F N ψ).mp
        (Group.Abelianization.commutator_le_ker (AlgEquiv.restrictNormalHom F) hψ),
      (hζ.autToPow_eq_one_iff ψ).mp
        (Group.Abelianization.commutator_le_ker (hζ.autToPow K) hψ)⟩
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
    have hm : (ringChar k : 𝓞 ℚ) ∉ v.asIdeal := by
      rw [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd]
      exact fun h ↦ hvk ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp h)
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

/-- **A decomposed generic prime splitting in a given abelian extension.** Let `K` be a number
field Galois over `ℚ`, and let `r : Gal(L/K) →* GL₂(k)` have image containing `SL₂(k)`, where
`k` has `q ≥ 4` elements and `2 [K : ℚ] < q`. For every abelian extension `F / K` such that `L`
and `F` lie in a common number field `M`, some rational prime is decomposed generic for `r` and
splits completely in `F`. -/
theorem exists_isDecomposedGenericPrime_and_ncard_primesOver_eq_finrank_of_range_toGL_le
    (F M : Type*) [Field F] [NumberField F] [Algebra K F] [IsAbelianGalois K F] [Field M]
    [NumberField M] [Algebra K M] [Algebra L M] [Algebra F M] [IsScalarTower K L M]
    [IsScalarTower K F M] (hr : SpecialLinearGroup.toGL.range ≤ r.range) (hk4 : 4 ≤ Nat.card k)
    (hk : 2 * finrank ℚ K < Nat.card k) :
    ∃ p, r.IsDecomposedGenericPrime p ∧
      ((span {(p : ℤ)}).primesOver (𝓞 F)).ncard = finrank ℚ F := by
  have : Finite k := Nat.finite_of_card_ne_zero (by omega)
  have hk0 : ringChar k ≠ 0 := CharP.ringChar_ne_zero_of_finite k
  have : NeZero (ringChar k) := ⟨hk0⟩
  -- A finite Galois extension `N / ℚ` containing `M` and a primitive `ℓ`-th root of unity.
  obtain ⟨N, _, _, _, i, ζ, hζ⟩ := exists_isGalois_algHom_isPrimitiveRoot M (ringChar k)
  let _ : Algebra M N := i.toRingHom.toAlgebra
  let _ : Algebra K N := ((algebraMap M N).comp (algebraMap K M)).toAlgebra
  let _ : Algebra L N := ((algebraMap M N).comp (algebraMap L M)).toAlgebra
  let _ : Algebra F N := ((algebraMap M N).comp (algebraMap F M)).toAlgebra
  have : IsScalarTower K L N := IsScalarTower.of_algebraMap_eq fun x ↦
    congrArg (algebraMap M N) (IsScalarTower.algebraMap_apply K L M x)
  have : IsScalarTower K F N := IsScalarTower.of_algebraMap_eq fun x ↦
    congrArg (algebraMap M N) (IsScalarTower.algebraMap_apply K F M x)
  have : IsGalois K N := IsGalois.tower_top_of_isGalois ℚ K N
  -- Some `τ` in the commutator subgroup of `Gal(N/K)` has all its conjugates under `Gal(N/ℚ)`
  -- coming from commutators with distinct eigenvalues.
  have : (AlgEquiv.restrictScalarsHom ℚ : Gal(N/K) →* Gal(N/ℚ)).range.Normal := by
    rw [AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom]
    infer_instance
  have hρ : SpecialLinearGroup.toGL.range ≤
      (r.comp (AlgEquiv.restrictNormalHom L : Gal(N/K) →* Gal(L/K))).range := by
    rwa [range_comp, range_eq_top_of_surjective _ (AlgEquiv.restrictNormalHom_surjective N),
      ← range_eq_map]
  obtain ⟨τ, -, hτ⟩ := TauCeti.exists_mem_commutator_forall_exists_separable_charpoly
    (AlgEquiv.restrictScalarsHom_injective ℚ) hρ hk4
    (by rwa [AlgEquiv.index_range_restrictScalarsHom])
  -- By the Chebotarev density theorem, the Frobenius fibre of `τ` contains a prime of norm `≠ ℓ`.
  obtain ⟨_, ⟨v, hv, rfl⟩, hvk⟩ := (((Chebotarev.infinite_frobeniusPrimeSet ℚ N
    (ConjClasses.mk (τ.restrictScalars ℚ))).image
      Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn).sdiff
        (Set.finite_singleton (ringChar k))).nonempty
  -- `hτ` is stated with the bundled `AlgEquiv.restrictScalarsHom` and `AlgEquiv.restrictNormalHom`,
  -- which apply as `restrictScalars` and `restrictNormal` by definition.
  exact ⟨_,
    isDecomposedGenericPrime_absNorm_and_ncard_primesOver_eq_finrank_of_mem_frobeniusPrimeSet
      F hk0 hζ hτ hv hvk⟩

/-- **Two-dimensional representations with large image are decomposed generic.** Let `K` be a
number field Galois over `ℚ`, and let `r : Gal(L/K) →* GL₂(k)` have image containing `SL₂(k)`,
where `k` has `q ≥ 4` elements and `2 [K : ℚ] < q`. Then `r` is decomposed generic. -/
theorem isDecomposedGeneric_of_range_toGL_le [NumberField L]
    (hr : SpecialLinearGroup.toGL.range ≤ r.range) (hk4 : 4 ≤ Nat.card k)
    (hk : 2 * finrank ℚ K < Nat.card k) : r.IsDecomposedGeneric :=
  have ⟨p, hp, _⟩ :=
    exists_isDecomposedGenericPrime_and_ncard_primesOver_eq_finrank_of_range_toGL_le K L hr hk4 hk
  isDecomposedGeneric_iff.mpr ⟨p, hp⟩

/-- **Decomposed genericity on an abelian extension.** Let `K` be a number field Galois over `ℚ`,
and let `r : Gal(L/K) →* GL₂(k)` have image containing `SL₂(k)`, where `k` has `q ≥ 4` elements
and `2 [K : ℚ] < q`. For an abelian extension `F / K` and a finite Galois extension `M / K`
containing `L` and `F`, the restriction of `r` to `F`, read on `Gal(M/F)`, is decomposed
generic. -/
theorem isDecomposedGeneric_comp_restrictNormalHom_comp_restrictScalarsHom_of_range_toGL_le
    {F M : Type*} [Field F] [NumberField F] [Algebra K F] [IsAbelianGalois K F] [Field M]
    [NumberField M] [Algebra K M] [Algebra L M] [Algebra F M] [IsScalarTower K L M]
    [IsScalarTower K F M] [NumberField L] [IsGalois K M]
    (hr : SpecialLinearGroup.toGL.range ≤ r.range) (hk4 : 4 ≤ Nat.card k)
    (hk : 2 * finrank ℚ K < Nat.card k) :
    ((r.comp (AlgEquiv.restrictNormalHom L)).comp
      (AlgEquiv.restrictScalarsHom K : Gal(M/F) →* Gal(M/K))).IsDecomposedGeneric :=
  have ⟨p, hp, hsplit⟩ :=
    exists_isDecomposedGenericPrime_and_ncard_primesOver_eq_finrank_of_range_toGL_le F M hr hk4 hk
  isDecomposedGeneric_iff.mpr ⟨p, hp.comp_restrictNormalHom_comp_restrictScalarsHom hsplit⟩

end DecomposedGeneric

end MonoidHom
