/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Genericity.DecomposedGeneric
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction
import TauCeti.NumberTheory.NumberField.Frobenius.Tower
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.NumberTheory.RamificationInertia.Splitting

/-!
# Decomposed genericity under inflation and restriction

A representation `ρ` of the absolute Galois group of a number field `K` on a finite-dimensional
vector space over a finite field factors through `Gal(L/K)` for a finite Galois extension `L / K`,
and decomposed genericity (`MonoidHom.IsDecomposedGenericPrime`) is stated for the representation
of `Gal(L/K)`. This file shows that the notion is attached to `ρ` itself and compares it along a
finite extension `F / K`:

* **Inflation.** If `M / K` is a larger finite Galois extension, a rational prime is decomposed
  generic for `r` exactly when it is decomposed generic for its inflation
  `r ∘ (Gal(M/K) → Gal(L/K))`. Frobenius elements above `Q` restrict to Frobenius elements
  below, and the inertia group of a prime of `M` restricts onto that of the prime of `L` below
  it (`NumberField.map_inertia_restrictNormalHom`); so the inertia and eigenvalue conditions
  match.
* **Descent.** If `K ⊆ F ⊆ L` and `p` is decomposed generic for the restriction of `r` to
  `Gal(L/F)`, then `p` is decomposed generic for `r`. The prime `p` splits completely in `F`,
  hence in `K` (`Ideal.ncard_primesOver_eq_finrank_tower_bot`), and every prime of `K` above `p`
  splits completely in `F` (`Ideal.ncard_primesOver_eq_finrank_tower_top`). So the decomposition
  groups in `Gal(L/K)` above `p` lie in `Gal(L/F)`
  (`Ideal.ncard_primesOver_eq_finrank_iff_forall_stabilizer_le_range_restrictScalarsHom`): a
  Frobenius element of `L / K` at a prime above `p` is a Frobenius element of `L / F`, the
  residue fields of `K` and `F` above `p` both having `p` elements, and the inertia groups of
  `L / K` and `L / F` coincide.
* **Ascent.** Conversely, if `K ⊆ F ⊆ L` and `p` is decomposed generic for `r` and splits
  completely in `F`, then `p` is decomposed generic for the restriction of `r` to `Gal(L/F)`. The
  residue fields of `K` and `F` above `p` both have `p` elements, so a Frobenius element of
  `L / F` is one of `L / K`, and the inertia groups of `L / F` lie in those of `L / K`.

Combining these, if `F / K` is any finite extension and `M / K` a finite Galois extension
containing `L` and `F`, a decomposed generic prime for `ρ|G_F`, read on `Gal(M/F)`, is decomposed
generic for `ρ`, and a decomposed generic prime for `ρ` that splits completely in `F` is
decomposed generic for `ρ|G_F`. Without the splitting hypothesis the converse fails: the trivial
two-dimensional representation over `𝔽₃` is decomposed generic over `ℚ` with witness `2`, but
over `ℚ(ζ₃)` the completely split primes are `≡ 1 mod 3`, so the eigenvalue ratio `1` equals the
prime in `𝔽₃`.

## Main results

* `MonoidHom.isDecomposedGenericPrime_comp_restrictNormalHom_iff`,
  `MonoidHom.isDecomposedGeneric_comp_restrictNormalHom_iff`: invariance under inflation.
* `MonoidHom.IsDecomposedGenericPrime.of_comp_restrictScalarsHom`,
  `MonoidHom.IsDecomposedGeneric.of_comp_restrictScalarsHom`: descent from `Gal(L/F)` to
  `Gal(L/K)`.
* `MonoidHom.IsDecomposedGenericPrime.of_comp_restrictNormalHom_comp_restrictScalarsHom`,
  `MonoidHom.IsDecomposedGeneric.of_comp_restrictNormalHom_comp_restrictScalarsHom`: descent along
  an arbitrary finite extension `F / K`.
* `MonoidHom.IsDecomposedGenericPrime.comp_restrictScalarsHom`,
  `MonoidHom.IsDecomposedGenericPrime.comp_restrictNormalHom_comp_restrictScalarsHom`: ascent of a
  decomposed generic prime to an intermediate field, respectively a finite extension, in which it
  splits completely.
* `MonoidHom.isDecomposedGenericPrime_comp_restrictScalarsHom_iff`,
  `MonoidHom.isDecomposedGenericPrime_comp_restrictNormalHom_comp_restrictScalarsHom_iff`: for
  primes splitting completely in `F`, decomposed genericity for `ρ` and for `ρ|G_F` agree.

## References

* P. B. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. V. Le Hung, J. Newton, P. Scholze,
  R. Taylor, J. A. Thorne, *Potential automorphy over CM fields*, Ann. of Math. 197 (2023),
  Definition 4.3.1.
* B. V. Le Hung, *A geometric prime switch for elliptic curves over totally real and CM fields*,
  discussion draft, Hexagon preprint 2610.00156v1 (2026), §4.4.
-/

public section

open Ideal Module NumberField

namespace MonoidHom

variable {k n : Type*} [Field k] [Fintype n] [DecidableEq n]

section Inflation

variable {K L M : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [Normal K L]
  [IsGalois K M] {r : Gal(L/K) →* GL n k} {p : ℕ}

/-- **Decomposed genericity is invariant under inflation.** For finite Galois extensions
`K ⊆ L ⊆ M` of number fields, a rational prime is decomposed generic for `r : Gal(L/K) →* GL n k`
exactly when it is decomposed generic for the inflation of `r` to `Gal(M/K)`. -/
@[simp]
theorem isDecomposedGenericPrime_comp_restrictNormalHom_iff :
    (r.comp (AlgEquiv.restrictNormalHom L : Gal(M/K) →* Gal(L/K))).IsDecomposedGenericPrime p ↔
      r.IsDecomposedGenericPrime p := by
  simp only [isDecomposedGenericPrime_iff, and_congr_right_iff]
  intro hp _ _
  have : Fact p.Prime := ⟨hp⟩
  -- The inertia condition at a prime of `M` is the inertia condition at the prime below it.
  have hker (Q : Ideal (𝓞 M)) [Q.IsPrime] : Q.inertia Gal(M/K) ≤
      (r.comp (AlgEquiv.restrictNormalHom L)).ker ↔ (Q.under (𝓞 L)).inertia Gal(L/K) ≤ r.ker := by
    rw [← comap_ker, ← Subgroup.map_le_iff_le_comap,
      NumberField.map_inertia_restrictNormalHom (M := L) Q]
  constructor
  · intro h Q _ _ σ hσ
    obtain ⟨⟨Q', _, _⟩⟩ := Q.nonempty_primesOver (S := 𝓞 M)
    have : Q'.LiesOver (span {(p : ℤ)}) := .trans Q' Q _
    have hunder : Q'.under (𝓞 L) = Q := (over_def Q' Q).symm
    obtain ⟨σ', hσ'⟩ := NumberField.exists_isArithFrobAt K Q'
      (ne_bot_of_liesOver_of_ne_bot (p := span {(p : ℤ)}) (by simpa using hp.ne_zero) Q')
    obtain ⟨hI, hgen⟩ := isGenericAt_iff.1 (h Q' σ' hσ')
    have hIQ : Q.inertia Gal(L/K) ≤ r.ker := hunder ▸ (hker Q').1 hI
    -- `σ` and the restriction of `σ'` are Frobenius elements at `Q`, so they differ by inertia.
    have hres : IsArithFrobAt (𝓞 K) (σ'.restrictNormal L) Q := hunder ▸ hσ'.restrictNormal
    have hrσ : r σ = r (σ'.restrictNormal L) := by
      rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← mem_ker]
      exact hIQ (hσ.mul_inv_mem_inertia hres)
    exact isGenericAt_iff.2 ⟨hIQ, hrσ ▸ hgen⟩
  · intro h Q' _ _ σ' hσ'
    obtain ⟨hI, hgen⟩ := isGenericAt_iff.1 (h (Q'.under (𝓞 L)) _ hσ'.restrictNormal)
    exact isGenericAt_iff.2 ⟨(hker Q').2 hI, hgen⟩

/-- **Decomposed genericity of a representation is invariant under inflation.** -/
@[simp]
theorem isDecomposedGeneric_comp_restrictNormalHom_iff :
    (r.comp (AlgEquiv.restrictNormalHom L : Gal(M/K) →* Gal(L/K))).IsDecomposedGeneric ↔
      r.IsDecomposedGeneric := by
  simp only [isDecomposedGeneric_iff, isDecomposedGenericPrime_comp_restrictNormalHom_iff]

end Inflation

section Descent

variable {K F L : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Field L]
  [NumberField L] [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L] [IsGalois K L]
  {r : Gal(L/K) →* GL n k} {p : ℕ}

/-- **Descent of decomposed generic primes.** For finite extensions `K ⊆ F ⊆ L` of number fields
with `L / K` Galois, a rational prime that is decomposed generic for the restriction of
`r : Gal(L/K) →* GL n k` to `Gal(L/F)` is decomposed generic for `r`. -/
theorem IsDecomposedGenericPrime.of_comp_restrictScalarsHom
    (h : (r.comp (AlgEquiv.restrictScalarsHom K : Gal(L/F) →* Gal(L/K))).IsDecomposedGenericPrime
      p) :
    r.IsDecomposedGenericPrime p := by
  obtain ⟨hp, hpk, hsplit, hgen⟩ := isDecomposedGenericPrime_iff.1 h
  have : Fact p.Prime := ⟨hp⟩
  rw [← RingOfIntegers.rank] at hsplit
  -- `p` splits completely in `K`, and every prime of `K` above `p` splits completely in `F`.
  have hsplitK : ((span {(p : ℤ)}).primesOver (𝓞 K)).ncard = finrank ℚ K := by
    rw [← RingOfIntegers.rank]
    exact ncard_primesOver_eq_finrank_tower_bot (T := 𝓞 F) _ hsplit
  refine isDecomposedGenericPrime_iff.2 ⟨hp, hpk, hsplitK, fun Q _ _ σ hσ ↦ ?_⟩
  have h𝔭 : ((Q.under (𝓞 K)).primesOver (𝓞 F)).ncard = finrank K F := by
    rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 F)]
    exact ncard_primesOver_eq_finrank_tower_top _ _ hsplit
  -- So the decomposition group of `Q` over `K` comes from `Gal(L/F)`.
  have hstab := (ncard_primesOver_eq_finrank_iff_forall_stabilizer_le_range_restrictScalarsHom
    (F := F) (Q.under (𝓞 K))).1 h𝔭 Q ⟨inferInstance, ⟨rfl⟩⟩
  obtain ⟨τ, rfl⟩ := hstab hσ.mem_stabilizer
  -- Both residue fields below `Q` have `p` elements, so `τ` is a Frobenius element over `F`.
  have hτ : IsArithFrobAt (𝓞 F) τ Q :=
    isArithFrobAt_of_isArithFrobAt_int_of_absNorm_eq (Q.under (𝓞 F))
      (absNorm_eq_of_ncard_primesOver_eq_finrank _ (RingOfIntegers.rank F ▸ hsplit)) Q
      (isArithFrobAt_int_of_absNorm_eq (Q.under (𝓞 K))
        (absNorm_eq_of_ncard_primesOver_eq_finrank _ hsplitK) Q hσ)
  obtain ⟨hI, hgenτ⟩ := isGenericAt_iff.1 (hgen Q τ hτ)
  refine isGenericAt_iff.2 ⟨fun g hg ↦ ?_, hgenτ⟩
  obtain ⟨g, rfl⟩ := hstab (Q.inertia_le_stabilizer hg)
  -- `g` and its image in `Gal(L/K)` act in the same way on `𝓞 L`.
  have hact (x : 𝓞 L) : AlgEquiv.restrictScalarsHom K g • x = g • x := by
    ext
    simp only [AlgEquiv.restrictScalarsHom_apply, algebraMap_smul_eq_apply,
      AlgEquiv.coe_restrictScalars]
  exact hI (by simpa only [mem_inertia, hact] using hg)

/-- **Descent of decomposed genericity.** For finite extensions `K ⊆ F ⊆ L` of number fields with
`L / K` Galois, if the restriction of `r : Gal(L/K) →* GL n k` to `Gal(L/F)` is decomposed generic,
then so is `r`. -/
theorem IsDecomposedGeneric.of_comp_restrictScalarsHom
    (h : (r.comp (AlgEquiv.restrictScalarsHom K : Gal(L/F) →* Gal(L/K))).IsDecomposedGeneric) :
    r.IsDecomposedGeneric :=
  have ⟨p, hp⟩ := isDecomposedGeneric_iff.1 h
  isDecomposedGeneric_iff.2 ⟨p, hp.of_comp_restrictScalarsHom⟩

end Descent

section Ascent

variable {K F L : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Field L]
  [NumberField L] [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
  {r : Gal(L/K) →* GL n k} {p : ℕ}

/-- **Ascent of decomposed generic primes.** For finite extensions `K ⊆ F ⊆ L` of number fields,
a decomposed generic prime for `r : Gal(L/K) →* GL n k` that splits completely in `F` is
decomposed generic for the restriction of `r` to `Gal(L/F)`. -/
theorem IsDecomposedGenericPrime.comp_restrictScalarsHom (h : r.IsDecomposedGenericPrime p)
    (hsplit : ((span {(p : ℤ)}).primesOver (𝓞 F)).ncard = finrank ℚ F) :
    (r.comp (AlgEquiv.restrictScalarsHom K : Gal(L/F) →* Gal(L/K))).IsDecomposedGenericPrime
      p := by
  obtain ⟨hp, hpk, -, hgen⟩ := isDecomposedGenericPrime_iff.1 h
  have : Fact p.Prime := ⟨hp⟩
  refine isDecomposedGenericPrime_iff.2 ⟨hp, hpk, hsplit, fun Q _ _ σ hσ ↦ ?_⟩
  -- Both residue fields below `Q` have `p` elements, so `σ` is a Frobenius element over `K`.
  have hσK : IsArithFrobAt (𝓞 K) (AlgEquiv.restrictScalarsHom K σ) Q :=
    isArithFrobAt_of_isArithFrobAt_int_of_absNorm_eq (Q.under (𝓞 K)) (h.absNorm_eq _) Q
      (isArithFrobAt_int_of_absNorm_eq (Q.under (𝓞 F))
        (absNorm_eq_of_ncard_primesOver_eq_finrank _ hsplit) Q hσ)
  obtain ⟨hI, hgenσ⟩ := isGenericAt_iff.1 (hgen Q _ hσK)
  refine isGenericAt_iff.2 ⟨fun g hg ↦ hI ?_, hgenσ⟩
  -- `g` and its image in `Gal(L/K)` act in the same way on `𝓞 L`, so the image is in the inertia
  -- group of `Q` over `K`.
  have hact (x : 𝓞 L) : AlgEquiv.restrictScalarsHom K g • x = g • x := by
    ext
    simp only [AlgEquiv.restrictScalarsHom_apply, algebraMap_smul_eq_apply,
      AlgEquiv.coe_restrictScalars]
  simpa only [mem_inertia, hact] using hg

/-- **Decomposed generic primes splitting completely in an intermediate field.** For finite
extensions `K ⊆ F ⊆ L` of number fields with `L / K` Galois, a rational prime that splits
completely in `F` is decomposed generic for `r : Gal(L/K) →* GL n k` exactly when it is decomposed
generic for the restriction of `r` to `Gal(L/F)`. Without the splitting hypothesis only the
descent direction holds. -/
theorem isDecomposedGenericPrime_comp_restrictScalarsHom_iff [IsGalois K L]
    (hsplit : ((span {(p : ℤ)}).primesOver (𝓞 F)).ncard = finrank ℚ F) :
    (r.comp (AlgEquiv.restrictScalarsHom K : Gal(L/F) →* Gal(L/K))).IsDecomposedGenericPrime p ↔
      r.IsDecomposedGenericPrime p :=
  ⟨.of_comp_restrictScalarsHom, (·.comp_restrictScalarsHom hsplit)⟩

end Ascent

section FiniteExtension

variable {K F L M : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Field L]
  [NumberField L] [Field M] [NumberField M] [Algebra K F] [Algebra K L] [Algebra K M]
  [Algebra F M] [Algebra L M] [IsScalarTower K F M] [IsScalarTower K L M] [Normal K L]
  [IsGalois K M] {r : Gal(L/K) →* GL n k} {p : ℕ}

/-- **Descent of decomposed generic primes along a finite extension.** Let `r : Gal(L/K) →* GL n k`
with `L / K` finite Galois, let `F / K` be a finite extension, and let `M / K` be a finite Galois
extension containing `L` and `F`. A rational prime that is decomposed generic for the restriction
of `r` to `F`, read on `Gal(M/F)`, is decomposed generic for `r`. -/
theorem IsDecomposedGenericPrime.of_comp_restrictNormalHom_comp_restrictScalarsHom
    (h : ((r.comp (AlgEquiv.restrictNormalHom L)).comp
      (AlgEquiv.restrictScalarsHom K : Gal(M/F) →* Gal(M/K))).IsDecomposedGenericPrime p) :
    r.IsDecomposedGenericPrime p :=
  isDecomposedGenericPrime_comp_restrictNormalHom_iff.1 h.of_comp_restrictScalarsHom

/-- **Descent of decomposed genericity along a finite extension.** Let `r : Gal(L/K) →* GL n k`
with `L / K` finite Galois, let `F / K` be a finite extension, and let `M / K` be a finite Galois
extension containing `L` and `F`. If the restriction of `r` to `F`, read on `Gal(M/F)`, is
decomposed generic, then so is `r`. -/
theorem IsDecomposedGeneric.of_comp_restrictNormalHom_comp_restrictScalarsHom
    (h : ((r.comp (AlgEquiv.restrictNormalHom L)).comp
      (AlgEquiv.restrictScalarsHom K : Gal(M/F) →* Gal(M/K))).IsDecomposedGeneric) :
    r.IsDecomposedGeneric :=
  isDecomposedGeneric_comp_restrictNormalHom_iff.1 h.of_comp_restrictScalarsHom

/-- **Ascent of decomposed generic primes along a finite extension.** Let
`r : Gal(L/K) →* GL n k` with `L / K` finite Galois, let `F / K` be a finite extension, and let
`M / K` be a finite Galois extension containing `L` and `F`. A decomposed generic prime for `r`
that splits completely in `F` is decomposed generic for the restriction of `r` to `F`, read on
`Gal(M/F)`. -/
theorem IsDecomposedGenericPrime.comp_restrictNormalHom_comp_restrictScalarsHom
    (h : r.IsDecomposedGenericPrime p)
    (hsplit : ((span {(p : ℤ)}).primesOver (𝓞 F)).ncard = finrank ℚ F) :
    ((r.comp (AlgEquiv.restrictNormalHom L)).comp
      (AlgEquiv.restrictScalarsHom K : Gal(M/F) →* Gal(M/K))).IsDecomposedGenericPrime p :=
  (isDecomposedGenericPrime_comp_restrictNormalHom_iff.2 h).comp_restrictScalarsHom hsplit

/-- **Decomposed generic primes splitting completely in a finite extension.** Let
`r : Gal(L/K) →* GL n k` with `L / K` finite Galois, let `F / K` be a finite extension, and let
`M / K` be a finite Galois extension containing `L` and `F`. A rational prime that splits
completely in `F` is decomposed generic for `r` exactly when it is decomposed generic for the
restriction of `r` to `F`, read on `Gal(M/F)`. -/
theorem isDecomposedGenericPrime_comp_restrictNormalHom_comp_restrictScalarsHom_iff
    (hsplit : ((span {(p : ℤ)}).primesOver (𝓞 F)).ncard = finrank ℚ F) :
    ((r.comp (AlgEquiv.restrictNormalHom L)).comp
      (AlgEquiv.restrictScalarsHom K : Gal(M/F) →* Gal(M/K))).IsDecomposedGenericPrime p ↔
      r.IsDecomposedGenericPrime p :=
  ⟨.of_comp_restrictNormalHom_comp_restrictScalarsHom,
    (·.comp_restrictNormalHom_comp_restrictScalarsHom hsplit)⟩

end FiniteExtension

end MonoidHom
