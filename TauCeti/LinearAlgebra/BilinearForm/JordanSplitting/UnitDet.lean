/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Henselian
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.RingTheory.Henselian.SquareClasses

/-!
# The unit determinant of a Jordan constituent

Let `N` be a Jordan splitting of a bilinear form `B` with respect to `π`. The form on the
constituent `N i` is `π ^ i • C` for a perfect pairing `C`, its unimodular rescaling
(`LinearMap.BilinForm.IsJordanSplitting.constituentForm`), unique when `π` is a
non-zero-divisor. The Gram determinant of `C` is a unit, determined by `C` up to the square of a
unit. So whether it is a square does not depend on the basis
(`LinearMap.BilinForm.IsJordanSplitting.IsSquareUnitDet`, characterized by
`LinearMap.BilinForm.IsJordanSplitting.isSquareUnitDet_iff`).

Over a Henselian local domain with finite residue field in which `2` is invertible, such as
`ℤ_p` for an odd prime `p`, a unit is a square exactly when its residue is, and a unimodular
symmetric form is determined by its rank and the square class of its determinant. A constituent is
thus determined up to isometry by its rank and by whether its unit determinant is a square
(`IsJordanSplitting.equivalent_restrict_iff_finrank_eq_and_isSquareUnitDet_iff`), and two
symmetric forms are isometric exactly when, at every scale, the constituents of Jordan splittings of
them have the same rank and the same unit determinant square class
(`LinearMap.BilinForm.IsJordanSplitting.equivalent_iff_forall_finrank_eq_and_isSquareUnitDet_iff`).
For `ℤ_p` this square class is the Legendre symbol of the unit determinant: these are the data of
the Conway–Sloane `p`-adic symbol at an odd prime.

Over any nontrivial commutative ring, the Gram determinant of `B` is, up to the square of a unit,
`π ^ (∑ i, nᵢ * i)` times the product of the unit determinants of the constituents, where `nᵢ` is
the rank of `N i` (`LinearMap.BilinForm.IsJordanSplitting.exists_det_toMatrix_eq_unit_sq_mul`):
in a basis collected from bases of the constituents, the Gram matrix is block diagonal, with
blocks `π ^ i` times the Gram matrices of the unimodular rescalings. The exponent is the weight
`Finsupp.weight id` of the ranks. This is the determinant condition on a Conway–Sloane `p`-adic
symbol.

## Main definitions

* `LinearMap.BilinForm.IsJordanSplitting.IsSquareUnitDet`: the unimodular rescaling of a constituent
  has square Gram determinant.

## Main results

* `LinearMap.BilinForm.IsJordanSplitting.isSquareUnitDet_iff`: the predicate may be tested on any
  rescaling and in any finite basis.
* `LinearMap.BilinForm.IsModular.isSquareUnitDet_isJordanSplitting_iff`: the unit determinant of a
  modular form, split as a single constituent.
* `LinearMap.BilinForm.IsJordanSplitting.exists_det_toMatrix_eq_unit_sq_mul`: the Gram determinant
  of `B` is `π ^ (∑ i, nᵢ * i)` times the product of the unit determinants of the constituents, up
  to the square of a unit.
* `LinearMap.BilinForm.IsJordanSplitting.isUnit_prod_det_constituentForm`,
  `LinearMap.BilinForm.IsJordanSplitting.det_toMatrix_ne_zero`: with respect to a
  non-zero-divisor `π`, the product of the unit determinants of the constituents is a unit; over a
  domain, a Jordan splitting with respect to `π ≠ 0` with free constituents forces a nonzero Gram
  determinant.
* `IsJordanSplitting.equivalent_restrict_iff_finrank_eq_and_isSquareUnitDet_iff`: at odd residue
  characteristic, two constituents of the same scale are isometric exactly when they have the same
  rank and the same unit determinant square class.
* `LinearMap.BilinForm.IsJordanSplitting.equivalent_iff_forall_finrank_eq_and_isSquareUnitDet_iff`:
  the ranks and unit determinant square classes of the constituents classify symmetric forms at odd
  residue characteristic.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, 92:1--92:2.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §7.
-/

public section

open Module

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : BilinForm R M} {π : R}
  {N : ℕ → Submodule R M}

/-- The `i`-th constituent of a Jordan splitting `N` of `B` with respect to `π` has **square unit
determinant** when its unimodular rescaling `h.constituentForm i`, with
`π ^ i • h.constituentForm i = B.restrict (N i)`, has a square Gram determinant in some finite
basis.

When `π` is a non-zero-divisor, the condition holds in every finite basis and may be tested on
any rescaling (`LinearMap.BilinForm.IsJordanSplitting.isSquareUnitDet_iff`). -/
def IsJordanSplitting.IsSquareUnitDet (h : B.IsJordanSplitting π N) (i : ℕ) : Prop :=
  ∃ (n : ℕ) (b : Basis (Fin n) R (N i)), IsSquare ((h.constituentForm i).toMatrix b).det

/-- **The unit determinant square class does not depend on choices.** If `π` is a
non-zero-divisor, then the `i`-th constituent has square unit determinant exactly when the
rescaling `C` with `π ^ i • C = B.restrict (N i)` has a square Gram determinant in a given finite
basis `b`. -/
theorem IsJordanSplitting.isSquareUnitDet_iff (h : B.IsJordanSplitting π N)
    (hπ : π ∈ nonZeroDivisors R) {i : ℕ} {C : BilinForm R (N i)}
    (hC : π ^ i • C = B.restrict (N i)) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι R (N i)) : h.IsSquareUnitDet i ↔ IsSquare (C.toMatrix b).det := by
  rw [(h.eq_constituentForm_iff hπ).mp hC]
  exact ⟨fun ⟨_, c, hc⟩ ↦ (isSquare_det_toMatrix_iff c b).mp hc, fun hb ↦
    ⟨_, b.reindex (Fintype.equivFin ι), (isSquare_det_toMatrix_iff _ b).mpr hb⟩⟩

/-- A constituent of rank zero has square unit determinant: its Gram matrix is empty, with
determinant `1`. -/
theorem IsJordanSplitting.isSquareUnitDet_of_finrank_eq_zero [IsLocalRing R] [Module.Flat R M]
    [Module.Finite R M] (h : B.IsJordanSplitting π N) {i : ℕ} (hi : finrank R (N i) = 0) :
    h.IsSquareUnitDet i := by
  have := h.free i; have := h.finite i
  exact ⟨0, (Module.finBasis R (N i)).reindex (finCongr hi), by simp [Matrix.det_isEmpty]⟩

/-- The unit determinant of a `π ^ i`-modular form `B = π ^ i • C`, split as a single constituent
(`LinearMap.BilinForm.IsModular.isJordanSplitting`), is the Gram determinant of `C`. -/
theorem IsModular.isSquareUnitDet_isJordanSplitting_iff {i : ℕ} (hmod : B.IsModular (π ^ i))
    (hπ : π ∈ nonZeroDivisors R) {C : BilinForm R M} (hC : π ^ i • C = B) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι R M) :
    hmod.isJordanSplitting.IsSquareUnitDet i ↔ IsSquare (C.toMatrix b).det := by
  have htop : (if i = i then ⊤ else ⊥ : Submodule R M) = ⊤ := ite_eq_left rfl
  rw [hmod.isJordanSplitting.isSquareUnitDet_iff hπ (C := C.restrict _)
    (by rw [← hC, restrict_smul]) (b.map (LinearEquiv.ofTop _ htop).symm)]
  -- The two Gram matrices agree entrywise: the basis of `⊤` is `b` itself.
  congr! 2

section Determinant

variable [Module.Finite R M]

/-- **The determinant of a Jordan splitting.** Let `N` be a Jordan splitting of `B` with respect
to `π`, and let `nᵢ` be the rank of the constituent `N i`. In any finite basis of the module, the
Gram determinant of `B` is, up to the square of a unit, `π ^ (∑ i, nᵢ * i)` times the product of
the Gram determinants of the unimodular rescalings of the nonzero constituents, computed in any
finite bases `d i` of the constituents.

Over `ℤ_p` with `π = p`, these determinants are units, so the valuation of the determinant of `B`
is `∑ i, nᵢ * i` and its unit part is the product of the unit determinants of the constituents,
up to the square of a unit. -/
theorem IsJordanSplitting.exists_det_toMatrix_eq_unit_sq_mul [Nontrivial R]
    (h : B.IsJordanSplitting π N) {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι R M)
    {κ : ℕ → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (d : ∀ i, Basis (κ i) R (N i)) :
    ∃ u : Rˣ, (B.toMatrix b).det = (u : R) ^ 2 * π ^ h.ranks.weight _root_.id *
      ∏ i ∈ h.ranks.support, ((h.constituentForm i).toMatrix (d i)).det := by
  classical
  have (i : ℕ) := Module.Free.of_basis (d i)
  have : Fintype {i // N i ≠ ⊥} := @Fintype.ofFinite _ h.hasFiniteSupport.to_subtype
  have hP : DirectSum.IsInternal fun i : {i // N i ≠ ⊥} ↦ N i :=
    DirectSum.isInternal_ne_bot_iff.mpr h.isInternal
  -- Compare `b` with the basis collected from the bases `d i` of the nonzero constituents.
  obtain ⟨u, hu⟩ := (Equivalent.refl B).exists_det_eq_unit_sq_mul_det b
    (hP.collectedBasis fun i ↦ d i)
  refine ⟨u, ?_⟩
  rw [hu, toMatrix_collectedBasis hP (fun i i' hii x hx y hy ↦
    h.apply_eq_zero i i' (fun e ↦ hii (Subtype.ext e)) x hx y hy), Matrix.det_blockDiagonal',
    mul_assoc]
  congr 1
  -- The block of scale `π ^ i` is `π ^ i` times the Gram matrix of the unimodular rescaling.
  have hblock (i : ℕ) : ((B.restrict (N i)).toMatrix (d i)).det =
      π ^ (h.ranks i * i) * ((h.constituentForm i).toMatrix (d i)).det := by
    rw [← h.pow_smul_constituentForm i, map_smul, Matrix.det_smul, ranks_apply,
      finrank_eq_card_basis (d i), ← pow_mul']
  rw [← Finset.prod_subtype h.ranks.support (fun _ ↦ h.mem_support_ranks_iff) fun i ↦
    ((B.restrict (N i)).toMatrix (d i)).det]
  simp only [hblock, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply,
    Finsupp.sum, _root_.id, smul_eq_mul]

/-- The Gram determinants of the unimodular rescalings of the constituents of a Jordan splitting
with respect to a non-zero-divisor `π`, in any finite bases, are units, and so is their product. -/
theorem IsJordanSplitting.isUnit_prod_det_constituentForm [Nontrivial R]
    (h : B.IsJordanSplitting π N) (hπ : π ∈ nonZeroDivisors R)
    {κ : ℕ → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (d : ∀ i, Basis (κ i) R (N i)) :
    IsUnit (∏ i ∈ h.ranks.support, ((h.constituentForm i).toMatrix (d i)).det) :=
  Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun i _ ↦
    (h.isModular i).isUnit_det_of_smul_eq (pow_mem hπ i) (h.pow_smul_constituentForm i) (d i)

/-- **A Jordan splitting forces a nonzero determinant.** Over a domain, if `B` has a Jordan
splitting with respect to `π ≠ 0` with free constituents, then the Gram determinant of `B` in any
finite basis is nonzero: it is a unit square times a power of `π` times the unit determinants of
the unimodular rescalings of the constituents. -/
theorem IsJordanSplitting.det_toMatrix_ne_zero [IsDomain R] [∀ i, Module.Free R (N i)]
    (h : B.IsJordanSplitting π N) (hπ : π ≠ 0) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι R M) : (B.toMatrix b).det ≠ 0 := by
  have := h.finite
  obtain ⟨u, hu⟩ := h.exists_det_toMatrix_eq_unit_sq_mul b fun i ↦ Module.finBasis R (N i)
  rw [hu]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 u.ne_zero) (pow_ne_zero _ hπ))
    (h.isUnit_prod_det_constituentForm (mem_nonZeroDivisors_of_ne_zero hπ) _).ne_zero

end Determinant

end CommRing

section Henselian

variable {R M M' : Type*} [CommRing R] [IsDomain R] [HenselianLocalRing R]
  [Finite (IsLocalRing.ResidueField R)] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M] [AddCommGroup M'] [Module R M'] [Module.Free R M'] [Module.Finite R M']
  {B : BilinForm R M} {B' : BilinForm R M'} {π : R} {N : ℕ → Submodule R M}
  {N' : ℕ → Submodule R M'}

/-- **Jordan constituents at odd residue characteristic.** Over a Henselian local domain with
finite residue field and two invertible, let `N` and `N'` be Jordan splittings of symmetric forms
`B` and `B'` with respect to the same nonzero `π`. Then the constituents `N i` and `N' i` are
isometric exactly when they have the same rank and the same unit determinant square class. -/
theorem IsJordanSplitting.equivalent_restrict_iff_finrank_eq_and_isSquareUnitDet_iff
    (h : B.IsJordanSplitting π N) (h' : B'.IsJordanSplitting π N') (hB : B.IsSymm)
    (hB' : B'.IsSymm) (h2 : IsUnit (2 : R)) (hπ : π ≠ 0) (i : ℕ) :
    (B.restrict (N i)).Equivalent (B'.restrict (N' i)) ↔
      finrank R (N i) = finrank R (N' i) ∧ (h.IsSquareUnitDet i ↔ h'.IsSquareUnitDet i) := by
  have := h.free i; have := h'.free i; have := h.finite i; have := h'.finite i
  have hπ₀ := mem_nonZeroDivisors_of_ne_zero hπ
  have hπi : π ^ i ∈ nonZeroDivisors R := pow_mem hπ₀ i
  set C := h.constituentForm i
  set C' := h'.constituentForm i
  have hC : π ^ i • C = B.restrict (N i) := h.pow_smul_constituentForm i
  have hC' : π ^ i • C' = B'.restrict (N' i) := h'.pow_smul_constituentForm i
  have hreg := IsSMulRegular.of_ne_zero (M := R) (pow_ne_zero i hπ)
  have hCs : C.IsSymm := hreg.isSymm_smul_iff.mp (hC ▸ hB.restrict (N i))
  have hC's : C'.IsSymm := hreg.isSymm_smul_iff.mp (hC' ▸ hB'.restrict (N' i))
  set b := Module.finBasis R (N i)
  set b' := Module.finBasis R (N' i)
  have hdet := (h.isModular i).isUnit_det_of_smul_eq hπi hC b
  have hdet' := (h'.isModular i).isUnit_det_of_smul_eq hπi hC' b'
  rw [h.isSquareUnitDet_iff hπ₀ hC b, h'.isSquareUnitDet_iff hπ₀ hC' b', ← hC, ← hC',
    equivalent_smul_iff (isRegular_iff_mem_nonZeroDivisors.mpr hπi),
    ← TauCeti.HenselianLocalRing.isSquare_mul_iff h2 hdet hdet']
  refine ⟨fun he ↦ ⟨he.some.toLinearEquiv.finrank_eq, he.isSquare_det_mul_det b b'⟩,
    fun ⟨hrank, hsq⟩ ↦ ?_⟩
  -- Compare the two rescalings in bases indexed by the same `Fin n`.
  set e := finCongr hrank.symm
  have hdet'' : IsUnit (C'.toMatrix (b'.reindex e)).det := by rwa [det_toMatrix_reindex]
  exact (hCs.equivalent_iff_isSquare_det_mul_det hC's h2 b (b'.reindex e) hdet hdet'').mpr
    (by rwa [det_toMatrix_reindex])

/-- **The unit determinant square classes classify forms at odd residue characteristic.** Over a
Henselian local domain with finite residue field and two invertible, let `N` and `N'` be Jordan
splittings of symmetric forms `B` and `B'` with respect to the same nonzero non-unit `π`. Then `B`
and `B'` are isometric exactly when, at every scale `π ^ i`, the constituents `N i` and `N' i`
have the same rank and the same unit determinant square class. -/
theorem IsJordanSplitting.equivalent_iff_forall_finrank_eq_and_isSquareUnitDet_iff
    (h : B.IsJordanSplitting π N) (h' : B'.IsJordanSplitting π N') (hB : B.IsSymm)
    (hB' : B'.IsSymm) (h2 : IsUnit (2 : R)) (hπ : π ≠ 0) (hπ' : ¬IsUnit π) :
    B.Equivalent B' ↔ ∀ i, finrank R (N i) = finrank R (N' i) ∧
      (h.IsSquareUnitDet i ↔ h'.IsSquareUnitDet i) := by
  rw [h.equivalent_iff_forall_equivalent_restrict h' hB h2 hπ hπ']
  exact forall_congr' fun i ↦
    h.equivalent_restrict_iff_finrank_eq_and_isSquareUnitDet_iff h' hB hB' h2 hπ i

end Henselian

end LinearMap.BilinForm
