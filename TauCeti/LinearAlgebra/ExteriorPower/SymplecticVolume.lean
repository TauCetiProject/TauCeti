/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import Mathlib.LinearAlgebra.ExteriorPower.BilinForm
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.Determinant.Line
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Bipartite
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Block
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Congruence
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Determinant
import TauCeti.Algebra.Ring.Invertible
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.PerfectPairing.Basis

/-!
# The symplectic volume of an alternating form

Let `B` be an alternating bilinear form on a finite free module `V` over a commutative ring `R`.
For a basis `b` of `V`, indexed by a finite linear order, the Gram matrix `G_b` of `B` is
alternating, and a change of basis with matrix `P` transforms it by congruence,
`G_c = Pᵀ G_b P`. The Pfaffian therefore transforms by `Pf G_c = det P * Pf G_b`
(`LinearMap.BilinForm.IsAlt.pfaffian_toMatrix_eq_det_mul`), exactly as the ordered wedge
`b₁ ∧ ⋯ ∧ bₙ` of the basis does. When `B` is perfect, `Pf G_b` is a unit and the element

  `B.symplecticVolume = (Pf G_b)⁻¹ • (b₁ ∧ ⋯ ∧ bₙ)` of `⋀ⁿ V`, `n = finrank R V`,

does not depend on `b` (`LinearMap.BilinForm.symplecticVolume_eq`). It is a generator of the
determinant line `⋀ⁿ V`: its coordinate in every basis is the unit `(Pf G_b)⁻¹`
(`LinearMap.BilinForm.isUnit_exteriorPowerFinrankEquiv_symplecticVolume`).

For a symplectic basis `(e₁, …, e_k, f₁, …, f_k)`, with `B (eᵢ, fⱼ) = δᵢⱼ` and the `eᵢ`, as well
as the `fⱼ`, pairwise orthogonal, the Gram matrix has Pfaffian `(-1) ^ (k (k - 1) / 2)`, so the
symplectic volume is `(-1) ^ (k (k - 1) / 2) • (e₁ ∧ ⋯ ∧ e_k ∧ f₁ ∧ ⋯ ∧ f_k)`
(`LinearMap.BilinForm.symplecticVolume_eq_neg_one_pow_smul_topVector`). In the interleaved order
`(e₁, f₁, …, e_k, f_k)`, where the Gram matrix is `Matrix.bipartiteSkew 1`, the sign disappears:
the symplectic volume is the ordered wedge `e₁ ∧ f₁ ∧ ⋯ ∧ e_k ∧ f_k`
(`LinearMap.BilinForm.symplecticVolume_eq_topVector_of_toMatrix_eq_bipartiteSkew_one`). In rank
two it is `b 0 ∧ b 1` for any basis `b` with `B (b 0) (b 1) = 1`
(`LinearMap.BilinForm.symplecticVolume_eq_topVector_of_apply_eq_one`). This is the Darboux
normalization of the volume of a symplectic module: it is defined through the Pfaffian, with no
division of `ωᵏ` by `k!`, so it is a generator in every characteristic.

Every isometry carries the symplectic volume of its source to that of its target
(`LinearEquiv.detLineCongr_symplecticVolume`); in particular a linear automorphism preserving `B`
fixes the symplectic volume. For a perfect `B` the symplectic volume commutes with extension of
scalars (`LinearMap.BilinForm.symplecticVolume_baseChange`). The induced form on the
determinant line pairs the symplectic volume with itself to `1`
(`LinearMap.BilinForm.exteriorPower_symplecticVolume_symplecticVolume`), so the symplectic volume
is a self-dual volume for `B`; any other self-dual volume differs from it by a unit `u` with
`u ^ 2 = 1` (`±1` over a domain of characteristic different from `2`).

## Main definitions

* `LinearMap.BilinForm.symplecticVolume B`: the symplectic volume of `B`, an element of
  `⋀[R]^(finrank R V) V`.

## Main results

* `LinearMap.BilinForm.IsAlt.pfaffian_toMatrix_eq_det_mul`: change of basis for the Pfaffian of
  the Gram matrix of an alternating form.
* `LinearMap.BilinForm.symplecticVolume_eq`: the symplectic volume computed in any basis.
* `LinearMap.BilinForm.isUnit_exteriorPowerFinrankEquiv_symplecticVolume`: for a perfect
  alternating form the symplectic volume generates the determinant line.
* `LinearMap.BilinForm.symplecticVolume_eq_neg_one_pow_smul_topVector`: the symplectic volume in
  a symplectic basis.
* `LinearMap.BilinForm.symplecticVolume_eq_topVector_of_toMatrix_eq_bipartiteSkew_one`: the
  symplectic volume is the ordered wedge of a symplectic basis in the interleaved order
  `(e₁, f₁, …, e_k, f_k)`.
* `LinearEquiv.detLineCongr_symplecticVolume`: isometries preserve the symplectic volume.
* `LinearMap.BilinForm.symplecticVolume_baseChange`: compatibility with extension of scalars.
* `LinearMap.BilinForm.exteriorPower_symplecticVolume_symplecticVolume`: self-duality.

## References

* A. Abdurrahman, A. Venkatesh, *Symplectic L-functions and symplectic Reidemeister torsion
  (mod squares)*, Invent. Math. 241 (2025); arXiv:2303.13436v1, §2.3 and Appendix B.7, where the
  volume of a symplectic local system is the ordered wedge of a symplectic basis.
-/

public section

open Module Matrix exteriorPower

namespace LinearMap.BilinForm

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {B : LinearMap.BilinForm R V}

section Basis

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

/-- The Gram matrix of a perfect alternating form has a unit Pfaffian. -/
theorem IsAlt.isUnit_pfaffian_toMatrix [B.IsPerfPair] (hB : B.IsAlt) (b : Basis ι R V) :
    IsUnit (toMatrix b B).pfaffian := by
  classical
  rw [isUnit_pfaffian_iff_isUnit_det _ (hB.transpose_toMatrix b) (hB.toMatrix_apply_self b)]
  exact Module.Basis.isUnit_det_of_isPerfPair b b B ‹_›

/-- **Change of basis for the Pfaffian of a Gram matrix**: for an alternating form and two finite
linearly ordered bases `b` and `c`, listed in increasing order by `eb` and `ec`, the Pfaffian of
the Gram matrix in `c` is the determinant of `c` in the basis `b` times the Pfaffian of the Gram
matrix in `b`. This is the same factor as for the ordered wedges of the bases
(`Module.Basis.topVector_eq_det_smul_topVector`). -/
theorem IsAlt.pfaffian_toMatrix_eq_det_mul (hB : B.IsAlt) (b : Basis ι R V) (c : Basis κ R V)
    {n : ℕ} (eb : Fin n ≃o ι) (ec : Fin n ≃o κ) :
    (toMatrix c B).pfaffian =
      (b.reindex eb.symm.toEquiv).det (c ∘ ec) * (toMatrix b B).pfaffian := by
  -- Reindex both bases by `Fin n` along their order isomorphisms, and compare them there.
  let b' := b.reindex eb.symm.toEquiv
  let c' := c.reindex ec.symm.toEquiv
  have hc' : ⇑c' = c ∘ ec := funext fun i ↦ by simp [c']
  have hGb : toMatrix b' B = (toMatrix b B).submatrix eb eb := by
    ext i j
    simp [toMatrix_apply, b']
  have hGc : toMatrix c' B = (toMatrix c B).submatrix ec ec := by
    ext i j
    simp [toMatrix_apply, hc']
  rw [← pfaffian_submatrix_orderIso _ ec, ← hGc, ← toMatrix_mul_basis_toMatrix b' c',
    ← pfaffian_submatrix_orderIso (toMatrix b B) eb, ← hGb]
  have h := pfaffian_mul_mul_transpose (b'.toMatrix c')ᵀ _ (hB.transpose_toMatrix b')
    (hB.toMatrix_apply_self b')
  rw [transpose_transpose] at h
  rw [h, det_transpose, Module.Basis.det_apply, hc']

/-- For an alternating form, `Pf G_c • (b₁ ∧ ⋯ ∧ bₙ) = Pf G_b • (c₁ ∧ ⋯ ∧ cₙ)` for any two finite
linearly ordered bases `b` and `c`, where `G_b` and `G_c` are the Gram matrices. -/
theorem IsAlt.pfaffian_toMatrix_smul_topVector [Nontrivial R] (hB : B.IsAlt)
    (b : Basis ι R V) (c : Basis κ R V) :
    (toMatrix c B).pfaffian • b.topVector = (toMatrix b B).pfaffian • c.topVector := by
  let eb := Fintype.orderIsoFinOfCardEq ι (finrank_eq_card_basis b).symm
  let ec := Fintype.orderIsoFinOfCardEq κ (finrank_eq_card_basis c).symm
  rw [hB.pfaffian_toMatrix_eq_det_mul b c eb ec, b.topVector_eq_det_smul_topVector c eb ec,
    smul_smul, mul_comm]

variable [Module.Free R V] [Module.Finite R V]

/-- The **symplectic volume** of a bilinear form `B` on a finite free module `V`: the element
`(Pf G)⁻¹ • (b₁ ∧ ⋯ ∧ bₙ)` of the determinant line `⋀ⁿ V`, `n = finrank R V`, for the basis
`b = Module.finBasis R V` with Gram matrix `G`. For an alternating `B` it does not depend on the
basis (`LinearMap.BilinForm.symplecticVolume_eq`), and for a perfect alternating `B` it is a
generator of `⋀ⁿ V` (`LinearMap.BilinForm.isUnit_exteriorPowerFinrankEquiv_symplecticVolume`).
For a symplectic basis `(e₁, …, e_k, f₁, …, f_k)` it is their ordered wedge up to the sign
`(-1) ^ (k (k - 1) / 2)` (`LinearMap.BilinForm.symplecticVolume_eq_neg_one_pow_smul_topVector`),
and in the interleaved order `(e₁, f₁, …, e_k, f_k)` it is exactly their ordered wedge
(`LinearMap.BilinForm.symplecticVolume_eq_topVector_of_toMatrix_eq_bipartiteSkew_one`). When the
Pfaffian is not a unit the inverse is the junk value `0` of `Ring.inverse`. Over the zero ring,
where `Module.finBasis` is not available and every exterior power is zero, it is `0`. -/
noncomputable def symplecticVolume (B : LinearMap.BilinForm R V) : ⋀[R]^(finrank R V) V := by
  classical
  exact if _ : Nontrivial R then
    Ring.inverse (toMatrix (finBasis R V) B).pfaffian • (finBasis R V).topVector
  else 0

/-- **The symplectic volume in any basis**: for an alternating form `B` and any finite linearly
ordered basis `b` with Gram matrix `G`, `B.symplecticVolume = (Pf G)⁻¹ • (b₁ ∧ ⋯ ∧ bₙ)`. -/
theorem symplecticVolume_eq [Nontrivial R] (hB : B.IsAlt) (b : Basis ι R V) :
    B.symplecticVolume = Ring.inverse (toMatrix b B).pfaffian • b.topVector := by
  set e := Fintype.orderIsoFinOfCardEq ι (finrank_eq_card_basis b).symm
  have hd : IsUnit (((finBasis R V).reindex (OrderIso.refl _).symm.toEquiv).det (b ∘ e)) := by
    rw [← show ⇑(b.reindex e.symm.toEquiv) = b ∘ e from funext fun i ↦ by simp]
    exact Module.Basis.isUnit_det _ _
  rw [symplecticVolume, dite_eq_left ‹_›, hB.pfaffian_toMatrix_eq_det_mul _ b (.refl _) e,
    (finBasis R V).topVector_eq_det_smul_topVector b (.refl _) e, Ring.mul_inverse_rev, smul_smul,
    mul_assoc, Ring.inverse_mul_cancel _ hd, mul_one]

/-- **The Pfaffian normalization of the symplectic volume**: for a perfect alternating form and
any finite linearly ordered basis `b` with Gram matrix `G`, `Pf G • B.symplecticVolume` is the
ordered wedge `b₁ ∧ ⋯ ∧ bₙ`. -/
theorem pfaffian_toMatrix_smul_symplecticVolume [Nontrivial R] [B.IsPerfPair] (hB : B.IsAlt)
    (b : Basis ι R V) :
    (toMatrix b B).pfaffian • B.symplecticVolume = b.topVector := by
  rw [symplecticVolume_eq hB b, smul_smul,
    Ring.mul_inverse_cancel _ (hB.isUnit_pfaffian_toMatrix b), one_smul]

/-- The coordinate of the symplectic volume in the trivialization of the determinant line given by
a basis `b` is the inverse of the Pfaffian of the Gram matrix in `b`. -/
@[simp]
theorem exteriorPowerFinrankEquiv_symplecticVolume (hB : B.IsAlt) (b : Basis ι R V) :
    b.exteriorPowerFinrankEquiv B.symplecticVolume = Ring.inverse (toMatrix b B).pfaffian := by
  nontriviality R
  rw [symplecticVolume_eq hB b, map_smul, b.exteriorPowerFinrankEquiv_apply_topVector, smul_eq_mul,
    mul_one]

/-- **The symplectic volume of a perfect alternating form generates the determinant line**: its
coordinate in every basis is a unit. -/
theorem isUnit_exteriorPowerFinrankEquiv_symplecticVolume [B.IsPerfPair] (hB : B.IsAlt)
    (b : Basis ι R V) : IsUnit (b.exteriorPowerFinrankEquiv B.symplecticVolume) := by
  rw [exteriorPowerFinrankEquiv_symplecticVolume hB b]
  exact (hB.isUnit_pfaffian_toMatrix b).ringInverse

/-- The symplectic volume of a perfect alternating form is nonzero. -/
theorem symplecticVolume_ne_zero [Nontrivial R] [B.IsPerfPair] (hB : B.IsAlt) :
    B.symplecticVolume ≠ 0 := by
  intro h
  have := isUnit_exteriorPowerFinrankEquiv_symplecticVolume hB (finBasis R V)
  rw [h, map_zero] at this
  exact not_isUnit_zero this

/-- **The symplectic volume of a symplectic basis.** Let `b` be a basis indexed by `ι ⊕ ι` in
which `B` has the standard symplectic Gram matrix `Matrix.J ι R`, so that `eᵢ = b (inr i)` and
`fᵢ = b (inl i)` satisfy `B (eᵢ, fⱼ) = δᵢⱼ` and the `eᵢ`, as well as the `fᵢ`, are pairwise
orthogonal. Then the symplectic volume is `(-1) ^ (k (k - 1) / 2)` times the ordered wedge
`e₁ ∧ ⋯ ∧ e_k ∧ f₁ ∧ ⋯ ∧ f_k`, where `k = card ι`. -/
theorem symplecticVolume_eq_neg_one_pow_smul_topVector [Nontrivial R] (b : Basis (ι ⊕ ι) R V)
    (hb : toMatrix b B = J ι R) :
    B.symplecticVolume = (-1 : R) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2) •
      (b.reindex ((Equiv.sumComm ι ι).trans toLex)).topVector := by
  set b' := b.reindex ((Equiv.sumComm ι ι).trans toLex)
  have hB : B.IsAlt := isAlt_of_toMatrix_eq_J hb
  -- In the order `e₁, …, e_k, f₁, …, f_k` the Gram matrix is `fromBlocks 0 1 (-1) 0`.
  have hG : toMatrix b' B = (fromBlocks 0 1 (-(1 : Matrix ι ι R)ᵀ) 0).submatrix ofLex ofLex := by
    ext x y
    obtain ⟨x, rfl⟩ := toLex.surjective x
    obtain ⟨y, rfl⟩ := toLex.surjective y
    have h (x y : ι ⊕ ι) : B (b x) (b y) = J ι R x y := by rw [← toMatrix_apply b, hb]
    rcases x with i | i <;> rcases y with j | j <;>
      simp [b', toMatrix_apply, h, J]
  have hpf : (toMatrix b' B).pfaffian = (-1) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2) := by
    rw [hG, pfaffian_fromBlocks_offDiagonal, det_one, mul_one]
  have hu : Ring.inverse ((-1 : R) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2)) =
      (-1) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2) := by
    simpa using TauCeti.ringInverse_neg_one_pow_mul (R := R) _ 1
  rw [symplecticVolume_eq hB b', ← hu, ← hpf]
  -- The two Pfaffians differ only in the `DecidableEq (ι ⊕ₗ ι)` instance used by `toMatrix`:
  -- `instDecidableEqLex` in `hpf`, and the one of the linear order in `symplecticVolume_eq`.
  congr!

/-- **The symplectic volume of an interleaved symplectic basis.** Let `b` be a basis indexed by
`Fin (2 * k)` in which `B` has the interleaved standard symplectic Gram matrix
`Matrix.bipartiteSkew 1`, so that `eᵢ = b (2 i)` and `fᵢ = b (2 i + 1)` satisfy
`B (eᵢ, fⱼ) = δᵢⱼ` and the `eᵢ`, as well as the `fᵢ`, are pairwise orthogonal. Then the
symplectic volume is the ordered wedge `e₁ ∧ f₁ ∧ ⋯ ∧ e_k ∧ f_k`. -/
theorem symplecticVolume_eq_topVector_of_toMatrix_eq_bipartiteSkew_one [Nontrivial R] {k : ℕ}
    (b : Basis (Fin (2 * k)) R V) (hb : toMatrix b B = bipartiteSkew 1) :
    B.symplecticVolume = b.topVector := by
  have hB : B.IsAlt := by
    rw [← Matrix.toBilin_toMatrix b B, hb, isAlt_toBilin_iff, isAlt_toBilin'_iff]
    refine ⟨bipartiteSkew_transpose _, fun i ↦ ?_⟩
    obtain ⟨i | i, rfl⟩ := (TauCeti.finSumFinInterleaveEquiv k).surjective i <;> simp
  rw [symplecticVolume_eq hB b, hb, pfaffian_bipartiteSkew, det_one, Ring.inverse_one, one_smul]

/-- **The symplectic volume in rank two**: if `b` is a basis of a module of rank two with
`B (b 0) (b 1) = 1`, then the symplectic volume of the alternating form `B` is `b 0 ∧ b 1`. -/
theorem symplecticVolume_eq_topVector_of_apply_eq_one [Nontrivial R] (hB : B.IsAlt)
    (b : Basis (Fin 2) R V)
    (hb : B (b 0) (b 1) = 1) : B.symplecticVolume = b.topVector := by
  rw [symplecticVolume_eq hB b, pfaffian_fin_two, toMatrix_apply, hb, Ring.inverse_one, one_smul]

/-- **The symplectic volume in rank zero** is the empty wedge product `1`. -/
theorem detLineEquivOfFinrankEqZero_symplecticVolume (h : finrank R V = 0) :
    TauCeti.detLineEquivOfFinrankEqZero h B.symplecticVolume = 1 := by
  nontriviality R
  have : IsEmpty (Fin (finrank R V)) := by rw [h]; infer_instance
  rw [symplecticVolume, dite_eq_left ‹_›, pfaffian_of_isEmpty, Ring.inverse_one, one_smul,
    (finBasis R V).topVector_eq_ιMulti rfl, TauCeti.detLineEquivOfFinrankEqZero_ιMulti]

/-- **The symplectic volume is self-dual**: the bilinear form induced by a perfect alternating
form `B` on the determinant line pairs the symplectic volume with itself to `1`. -/
theorem exteriorPower_symplecticVolume_symplecticVolume [B.IsPerfPair] (hB : B.IsAlt) :
    B.exteriorPower (finrank R V) B.symplecticVolume B.symplecticVolume = 1 := by
  nontriviality R
  set b := finBasis R V
  have hG := hB.isUnit_pfaffian_toMatrix b
  have htop : B.exteriorPower (finrank R V) b.topVector b.topVector =
      (toMatrix b B).pfaffian ^ 2 := by
    rw [b.topVector_eq_ιMulti rfl, bilinForm_ιMulti_ιMulti,
      pfaffian_sq _ (hB.transpose_toMatrix b) (hB.toMatrix_apply_self b), ← det_transpose]
    congr 1
    ext i j
    simp [toMatrix_apply]
  rw [symplecticVolume_eq hB b, map_smul, map_smul, LinearMap.smul_apply, htop, smul_eq_mul,
    smul_eq_mul]
  linear_combination (Ring.inverse (toMatrix b B).pfaffian * (toMatrix b B).pfaffian + 1) *
    Ring.inverse_mul_cancel _ hG

end Basis

section Isometry

variable [Module.Free R V] [Module.Finite R V]
  {W : Type*} [AddCommGroup W] [Module R W] [Module.Free R W] [Module.Finite R W]

/-- **Isometries preserve the symplectic volume**: an isomorphism `e : V ≃ W` carrying an
alternating form `B'` on `W` back to `B` sends the symplectic volume of `B` to that of `B'`. -/
theorem _root_.LinearEquiv.detLineCongr_symplecticVolume {B' : LinearMap.BilinForm R W}
    (hB' : B'.IsAlt) (e : V ≃ₗ[R] W) (he : ∀ x y, B' (e x) (e y) = B x y) :
    e.detLineCongr B.symplecticVolume = B'.symplecticVolume := by
  -- Over the zero ring every exterior power is zero.
  rcases subsingleton_or_nontrivial R with _ | _
  · exact (Module.subsingleton R _).elim _ _
  have hB : B.IsAlt := fun x ↦ by rw [← he, hB'.self_eq_zero]
  set b := finBasis R V
  have hG : toMatrix (b.map e) B' = toMatrix b B := by
    ext i j
    simp [toMatrix_apply, he]
  have htop : e.detLineCongr b.topVector = (b.map e).topVector := by
    rw [b.topVector_eq_ιMulti rfl, (b.map e).topVector_eq_ιMulti e.finrank_eq.symm,
      LinearEquiv.detLineCongr_ιMulti]
    -- Both sides wedge the family `e ∘ b`, reindexed by casts of `Fin (finrank R V)` that agree
    -- definitionally.
    congr 1
  rw [symplecticVolume_eq hB b, symplecticVolume_eq hB' (b.map e), hG, map_smul, htop]

end Isometry

section BaseChange

open scoped TensorProduct

variable [Module.Free R V] [Module.Finite R V] (A : Type*) [CommRing A] [Algebra R A]

/-- **The symplectic volume commutes with extension of scalars**: for a perfect alternating form
`B` and a commutative `R`-algebra `A`, the symplectic volume of the base change `B.baseChange A`
is the image of `1 ⊗ B.symplecticVolume` under the identification
`A ⊗[R] ⋀ⁿ V ≃ ⋀ⁿ (A ⊗[R] V)` of `exteriorPower.baseChangeEquiv`, read in the degree
`finrank A (A ⊗[R] V) = n` through `h`. For nontrivial `A` this equality is
`Module.finrank_baseChange`. -/
theorem symplecticVolume_baseChange [B.IsPerfPair] (hB : B.IsAlt)
    (h : finrank R V = finrank A (A ⊗[R] V)) :
    (B.baseChange A).symplecticVolume =
      LinearEquiv.ofEq _ _ (congrArg (⋀[A]^· (A ⊗[R] V)) h)
        (exteriorPower.baseChangeEquiv R V A _ (1 ⊗ₜ B.symplecticVolume)) := by
  -- Over the zero ring every exterior power is zero.
  rcases subsingleton_or_nontrivial A with _ | _
  · exact (Module.subsingleton A _).elim _ _
  have : Nontrivial R := RingHom.domain_nontrivial (algebraMap R A)
  set b := finBasis R V
  set bA := b.baseChange A
  have hP := hB.isUnit_pfaffian_toMatrix b
  -- The Gram matrix of the base change in `bA` is the image of the Gram matrix of `B` in `b`.
  have hvol : (B.baseChange A).symplecticVolume =
      algebraMap R A (Ring.inverse (toMatrix b B).pfaffian) • bA.topVector := by
    rw [symplecticVolume_eq hB.baseChange bA, toMatrix_baseChange, pfaffian_map,
      hP.map_ringInverse]
  -- The `R`-scalar becomes an `A`-scalar, which both `A`-linear identifications preserve.
  rw [hvol, symplecticVolume_eq hB b, TensorProduct.tmul_smul,
    ← algebraMap_smul A _ ((1 : A) ⊗ₜ[R] b.topVector), map_smul, map_smul,
    b.baseChangeEquiv_tmul_topVector A h]

end BaseChange

end LinearMap.BilinForm
