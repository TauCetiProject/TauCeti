/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.HodgeStar
public import TauCeti.LinearAlgebra.ExteriorPower.SesquilinearForm
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

import TauCeti.Algebra.Ring.Int.Units

/-!
# The exterior operator of a sesquilinear form

Let `M` be a finite free module over a commutative ring `R`, `σ : R →+* R` a ring endomorphism,
`H : M →ₛₗ[σ] M →ₗ[R] R` a `σ`-sesquilinear form and `vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R` a
trivialisation of the top exterior power. For complementary degrees `k + l = finrank R M` there is
exactly one `σ`-semilinear operator `L : ⋀[R]^l M → ⋀[R]^k M` whose wedge pairing reproduces the
Gram pairing of `H` on `⋀[R]^l M`:

  `vol (L (u₁ ∧ ⋯ ∧ u_l) ∧ y) = det [H uᵢ (·)] (y)`.

This is the conjugate-linear Hodge star of Ichino and Prasanna: for `M` four-dimensional over a
quadratic extension `E/F` with its Galois involution `σ` and `k = l = 2`, it is the operator on
`⋀²M` which, for Hermitian `H`, squares to the volume of `H` and turns `⋀²M` into a module over a
quaternion algebra (neither fact is proved here). Since the wedge pairing is perfect, `L` is the
composite of the Gram map `⋀[R]^l M →ₛₗ[σ] (⋀[R]^l M)^*` of `LinearMap.sesqExteriorPower` with the
inverse of the wedge pairing `⋀[R]^k M ≃ₗ[R] (⋀[R]^l M)^*`. Neither Hermitian symmetry nor
nondegeneracy of `H` is needed.

## Main definitions

* `LinearMap.IsExteriorStar H vol hkl L`: `L` satisfies the defining wedge-pairing identity on pure
  wedges.
* `LinearMap.exteriorStar H vol hkl`: the exterior operator.

## Main results

* `LinearMap.isExteriorStar_iff`: the defining identity holds on pure wedges if and only if it
  holds on all of `⋀[R]^l M`.
* `LinearMap.isExteriorStar_iff_eq` and `LinearMap.existsUnique_isExteriorStar`: the exterior
  operator exists and is unique.
* `LinearMap.exteriorStar_zero`: the operator of the zero form vanishes in positive degree.
* `LinearMap.smul_exteriorStar_of_apply_eq_mul`: replacing `vol` by `α • vol` replaces the
  operator by `α⁻¹` times it.
* `LinearMap.BilinForm.exteriorStar_eq_hodgeStar_symm`: for `σ = id` and a perfect
  (bijective) bilinear form, the exterior operator is the inverse of Mathlib's
  `exteriorPower.hodgeStar`.
* `LinearMap.IsOrthoᵢ.smul_exteriorStar_exteriorPower`: for a basis orthogonal for `H`, the
  operator sends each exterior-power basis vector to a multiple of the complementary one.

## References

* A. Ichino and K. Prasanna, *Hodge classes and the Jacquet–Langlands correspondence*,
  §5.2 (pp. 27–29).
-/

public section

noncomputable section

open Module exteriorPower

namespace LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {σ : R →+* R} {k l : ℕ}

/-- `L` is the *exterior operator* of the `σ`-sesquilinear form `H` relative to the trivialisation
`vol` of the top exterior power: for every pure wedge `u₁ ∧ ⋯ ∧ u_l` and every `y ∈ ⋀[R]^l M`, the
wedge pairing of `L (u₁ ∧ ⋯ ∧ u_l)` with `y` is the determinant pairing of `H u₁ ∧ ⋯ ∧ H u_l`
with `y` (Ichino–Prasanna, §5.2). -/
def IsExteriorStar (H : M →ₛₗ[σ] M →ₗ[R] R) (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    (hkl : k + l = finrank R M) (L : ⋀[R]^l M →ₛₗ[σ] ⋀[R]^k M) : Prop :=
  ∀ (u : Fin l → M) (y : ⋀[R]^l M),
    wedgePairing vol hkl (L (ιMulti R l u)) y = pairingDual R M l (ιMulti R l fun i ↦ H (u i)) y

/-- The definition of `LinearMap.IsExteriorStar`: the defining identity on pure wedges. -/
theorem isExteriorStar_def {H : M →ₛₗ[σ] M →ₗ[R] R} {vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R}
    {hkl : k + l = finrank R M} {L : ⋀[R]^l M →ₛₗ[σ] ⋀[R]^k M} :
    IsExteriorStar H vol hkl L ↔ ∀ (u : Fin l → M) (y : ⋀[R]^l M),
      wedgePairing vol hkl (L (ιMulti R l u)) y =
        pairingDual R M l (ιMulti R l fun i ↦ H (u i)) y :=
  Iff.rfl

/-- An exterior operator satisfies the defining identity on every pure wedge. -/
theorem IsExteriorStar.wedgePairing_apply_ιMulti {H : M →ₛₗ[σ] M →ₗ[R] R}
    {vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R} {hkl : k + l = finrank R M}
    {L : ⋀[R]^l M →ₛₗ[σ] ⋀[R]^k M} (hL : IsExteriorStar H vol hkl L) (u : Fin l → M)
    (y : ⋀[R]^l M) :
    wedgePairing vol hkl (L (ιMulti R l u)) y = pairingDual R M l (ιMulti R l fun i ↦ H (u i)) y :=
  hL u y

/-- The defining identity of the exterior operator holds on pure wedges if and only if it holds
on every element of `⋀[R]^l M`, with the Gram form `H.sesqExteriorPower l` on the right. -/
theorem isExteriorStar_iff {H : M →ₛₗ[σ] M →ₗ[R] R} {vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R}
    {hkl : k + l = finrank R M} {L : ⋀[R]^l M →ₛₗ[σ] ⋀[R]^k M} :
    IsExteriorStar H vol hkl L ↔
      ∀ x y, wedgePairing vol hkl (L x) y = H.sesqExteriorPower l x y := by
  refine ⟨fun h x y ↦ ?_, fun h u y ↦ by rw [h, sesqExteriorPower_ιMulti_eq_pairingDual H]⟩
  have hcomp : (wedgePairing vol hkl).comp L = H.sesqExteriorPower l :=
    ext_on_range (ιMulti_span R l M) fun u ↦ LinearMap.ext fun y ↦ by
      rw [comp_apply, h, sesqExteriorPower_ιMulti_eq_pairingDual H]
  exact congr_fun₂ hcomp x y

variable [Module.Finite R M] [Module.Free R M]

/-- The *exterior operator* `⋀[R]^l M →ₛₗ[σ] ⋀[R]^k M` of a `σ`-sesquilinear form `H` relative to
a trivialisation `vol` of the top exterior power, for complementary degrees `k + l = finrank R M`:
the unique `σ`-semilinear map with `vol (exteriorStar x ∧ y) = H.sesqExteriorPower l x y`
(`LinearMap.isExteriorStar_iff_eq`). It is the Gram map of `H` on `⋀[R]^l M` followed by the
inverse of the perfect wedge pairing. -/
def exteriorStar (H : M →ₛₗ[σ] M →ₗ[R] R) (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    (hkl : k + l = finrank R M) : ⋀[R]^l M →ₛₗ[σ] ⋀[R]^k M :=
  ((wedgePairing vol hkl).toPerfPair.symm : Dual R (⋀[R]^l M) →ₗ[R] ⋀[R]^k M) ∘ₛₗ
    H.sesqExteriorPower l

/-- The defining identity of the exterior operator: its wedge pairing with `y` is the Gram
pairing of `H` on `⋀[R]^l M`. It is not a `simp` lemma: `simp` unfolds the abbreviation
`exteriorPower.wedgePairing` before it could apply. -/
theorem wedgePairing_exteriorStar_apply (H : M →ₛₗ[σ] M →ₗ[R] R)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (hkl : k + l = finrank R M) (x y : ⋀[R]^l M) :
    wedgePairing vol hkl (H.exteriorStar vol hkl x) y = H.sesqExteriorPower l x y := by
  rw [← toPerfPair_apply, exteriorStar, comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]

/-- The exterior operator satisfies the defining identity of `LinearMap.IsExteriorStar`. -/
theorem isExteriorStar_exteriorStar (H : M →ₛₗ[σ] M →ₗ[R] R)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (hkl : k + l = finrank R M) :
    IsExteriorStar H vol hkl (H.exteriorStar vol hkl) :=
  isExteriorStar_iff.2 (wedgePairing_exteriorStar_apply H vol hkl)

/-- An operator is the exterior operator of `H` if and only if it satisfies the defining
wedge-pairing identity. -/
theorem isExteriorStar_iff_eq {H : M →ₛₗ[σ] M →ₗ[R] R} {vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R}
    {hkl : k + l = finrank R M} {L : ⋀[R]^l M →ₛₗ[σ] ⋀[R]^k M} :
    IsExteriorStar H vol hkl L ↔ L = H.exteriorStar vol hkl := by
  refine ⟨fun h ↦ LinearMap.ext fun x ↦ (wedgePairing vol hkl).toPerfPair.injective ?_,
    fun h ↦ h ▸ isExteriorStar_exteriorStar H vol hkl⟩
  refine LinearMap.ext fun y ↦ ?_
  rw [toPerfPair_apply, toPerfPair_apply, wedgePairing_exteriorStar_apply,
    isExteriorStar_iff.1 h]

/-- **Existence and uniqueness of the exterior operator** (Ichino–Prasanna, §5.2): for every
`σ`-sesquilinear form `H` and trivialisation `vol` of the top exterior power there is exactly one
`σ`-semilinear `L : ⋀[R]^l M → ⋀[R]^k M` with the defining wedge-pairing identity. -/
theorem existsUnique_isExteriorStar (H : M →ₛₗ[σ] M →ₗ[R] R)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (hkl : k + l = finrank R M) :
    ∃! L : ⋀[R]^l M →ₛₗ[σ] ⋀[R]^k M, IsExteriorStar H vol hkl L :=
  ⟨H.exteriorStar vol hkl, isExteriorStar_exteriorStar H vol hkl,
    fun _ ↦ isExteriorStar_iff_eq.1⟩

/-- In positive degree the exterior operator of the zero form is zero. -/
@[simp]
theorem exteriorStar_zero [NeZero l] (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    (hkl : k + l = finrank R M) : (0 : M →ₛₗ[σ] M →ₗ[R] R).exteriorStar vol hkl = 0 := by
  rw [exteriorStar, sesqExteriorPower_zero, comp_zero]

/-- **Rescaling the trivialisation**: if `vol' = α • vol`, then `α` times the exterior operator
for `vol'` is the exterior operator for `vol`. Since `vol` and `vol'` are both isomorphisms, `α`
is a unit, so the operator for `α • vol` is `α⁻¹` times the operator for `vol`. -/
theorem smul_exteriorStar_of_apply_eq_mul (H : M →ₛₗ[σ] M →ₗ[R] R)
    {vol vol' : ⋀[R]^(finrank R M) M ≃ₗ[R] R} (hkl : k + l = finrank R M) {α : R}
    (h : ∀ z, vol' z = α * vol z) :
    α • H.exteriorStar vol' hkl = H.exteriorStar vol hkl := by
  refine LinearMap.ext fun x ↦ (wedgePairing vol hkl).toPerfPair.injective <|
    LinearMap.ext fun y ↦ ?_
  simp only [toPerfPair_apply, LinearMap.smul_apply, map_smul, smul_eq_mul,
    ← wedgePairing_apply_of_apply_eq_mul hkl h, wedgePairing_exteriorStar_apply]

/-- For `σ = id` and a perfect (`Function.Bijective B`) bilinear form `B`, the exterior operator
is the inverse of Mathlib's Hodge star `exteriorPower.hodgeStar`, which is characterised by
`B.exteriorPower l (⋆x) y = vol (x ∧ y)`. No symmetry of `B` is needed. -/
theorem BilinForm.exteriorStar_eq_hodgeStar_symm (B : LinearMap.BilinForm R M)
    (hB : Function.Bijective B) (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    (hkl : k + l = finrank R M) :
    LinearMap.exteriorStar B vol hkl =
      ((hodgeStar B hB vol hkl).symm : ⋀[R]^l M →ₗ[R] ⋀[R]^k M) := by
  refine (isExteriorStar_iff_eq.1 (isExteriorStar_iff.2 fun x y ↦ ?_)).symm
  obtain ⟨z, rfl⟩ := (hodgeStar B hB vol hkl).surjective x
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    BilinForm.sesqExteriorPower_eq_exteriorPower]
  simp

/-- **The exterior operator in an orthogonal basis** (Ichino–Prasanna, p. 29): if the basis `b`
is orthogonal for `H`, and `s` and `t` are complementary sets of indices of sizes `k` and `l`,
then `vol b.topVector • L e_t = sign s • (∏ i ∈ t, H (b i) (b i)) • e_s`, where `e_s` is the
exterior-power basis vector of `s` and `sign s` its shuffle sign. As `vol b.topVector` is a unit,
this determines `L` on every basis vector. -/
theorem IsOrthoᵢ.smul_exteriorStar_exteriorPower [Nontrivial R] {H : M →ₛₗ[σ] M →ₗ[R] R}
    {ι : Type*} [LinearOrder ι] [Fintype ι] {b : Basis ι R M} (hH : H.IsOrthoᵢ b)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (hkl : k + l = finrank R M)
    {s : Set.powersetCard ι k} {t : Set.powersetCard ι l} (hst : Disjoint s.val t.val) :
    vol b.topVector • H.exteriorStar vol hkl (b.exteriorPower l t) =
      Set.powersetCard.sign s • (∏ i ∈ (t : Finset ι), H (b i) (b i)) •
        b.exteriorPower k s := by
  have hcard : k + l = Fintype.card ι := hkl.trans (finrank_eq_card_basis b)
  have hs : s = Set.powersetCard.compl hcard t :=
    (Set.powersetCard.disjoint_iff_eq_compl hcard).1 hst
  refine (wedgePairing vol hkl).toPerfPair.injective ((b.exteriorPower l).ext fun u ↦ ?_)
  simp only [toPerfPair_apply, map_smul, map_zsmul_unit, LinearMap.smul_apply,
    wedgePairing_exteriorStar_apply, hH.sesqExteriorPower_exteriorPower,
    wedgePairing_exteriorPower_apply vol hkl b, Set.powersetCard.disjoint_iff_eq_compl hcard, hs,
    (Set.powersetCard.compl hcard).apply_eq_iff_eq]
  rcases eq_or_ne t u with rfl | htu
  · -- The two shuffle signs cancel, as `sign ^ 2 = 1`.
    have hsign :=
      Int.cast_units_sq (R := R) (Set.powersetCard.sign (Set.powersetCard.compl hcard t))
    simp only [ite_true, Units.smul_def, zsmul_eq_mul, smul_eq_mul]
    linear_combination (-(vol b.topVector * ∏ i ∈ (t : Finset ι), H (b i) (b i))) * hsign
  · simp [htu]

end LinearMap
