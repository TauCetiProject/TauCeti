/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.HodgeStar
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
public import TauCeti.LinearAlgebra.Matrix.Dual.Basic
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.ExteriorPower.ExteriorStar
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import Mathlib.RingTheory.FiniteType

/-!
# Functoriality and the square of the Hodge star

Let `M` be a finite free module over a commutative ring `R`, with a trivialisation
`vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R` of its top exterior power and a bilinear form `B` with
bijective Gram map `M → M^*`. For `k + l = finrank R M`, Mathlib's Hodge star
`⋆ : ⋀[R]^k M ≃ₗ[R] ⋀[R]^l M` is the linear map with `⟨⋆x, y⟩ = vol (x ∧ y)`, where `⟨·, ·⟩` is the
form induced by `B`. This file determines its square, its behaviour under isometries and its value
on the wedge of a part of a basis.

The last section specializes the Hodge star to the module `Rⁿ`, for a nontrivial ring `R`, with the
dot product as its form and the volume in which the standard basis, in its given order, has volume
one. No conjugation occurs, over the complex numbers either.

## Main definitions

* `TauCeti.stdHodgeStar`: the Hodge star `⋀ᵏ Rⁿ ≃ ⋀ˡ Rⁿ` of `Rⁿ`, for `k + l = n`.

## Main results

* `exteriorPower.exteriorPower_hodgeStar_apply`: the characterization `⟨⋆x, y⟩ = vol (x ∧ y)`.
* `exteriorPower.discr_smul_hodgeStar_hodgeStar`: for a symmetric form, `⋆⋆x` multiplied by the
  discriminant is `(-1) ^ (k * l) • x`.
* `exteriorPower.discr_mul_wedgePairing_hodgeStar`: `vol (x ∧ ⋆y)` multiplied by the discriminant
  is `⟨x, y⟩`.
* `exteriorPower.hodgeStar_map_of_isIsometry`: an isometry `f` satisfies `⋆ ∘ ⋀f = det f • ⋀f ∘ ⋆`.
* `exteriorPower.hodgeStar_ιMulti_basis_inl`: the Hodge star of the wedge of the first `k` vectors
  of a basis is a multiple of the wedge of the vectors dual to the remaining ones.
* `TauCeti.discr_dotProductBilin`: the dot product has discriminant one.
* `TauCeti.stdHodgeStar_basis_exteriorPower`: the value `± e_(Iᶜ)` of `⋆` on the wedge `e_I` of
  standard basis vectors.
* `TauCeti.stdHodgeStar_stdHodgeStar`: `⋆⋆ = (-1) ^ (k * l)` on `⋀ᵏ Rⁿ`.
* `TauCeti.wedgePairing_stdHodgeStar`: `vol (α ∧ ⋆β) = ⟨α, β⟩`.
-/

public section

open Module Function

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Free R M] (B : LinearMap.BilinForm R M) (hB : Bijective B)
  (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) {k l : ℕ}

/-- **The characterization of the Hodge star**: `⟨⋆x, y⟩ = vol (x ∧ y)`, where `⟨·, ·⟩` is the form
induced by `B` on `⋀[R]^l M`. -/
theorem exteriorPower_hodgeStar_apply (hkl : k + l = finrank R M) (x : ⋀[R]^k M)
    (y : ⋀[R]^l M) :
    B.exteriorPower l (hodgeStar B hB vol hkl x) y = wedgePairing vol hkl x y := by
  simp

/-- **The square of the Hodge star**: for a symmetric form,
`B.discr vol • ⋆⋆x = (-1) ^ (k * l) • x` for `x` of degree `k` and `k + l = finrank R M`. -/
theorem discr_smul_hodgeStar_hodgeStar (hsymm : B.IsSymm) (hkl : k + l = finrank R M)
    (hlk : l + k = finrank R M) (x : ⋀[R]^k M) :
    B.discr vol • hodgeStar B hB vol hlk (hodgeStar B hB vol hkl x) = (-1 : R) ^ (k * l) • x := by
  have h := LinearMap.IsSymm.exteriorStar_exteriorStar (σ := RingHom.id R) (fun _ ↦ rfl)
    (LinearMap.BilinForm.isSymm_iff.mp hsymm) vol hlk hkl
    (hodgeStar B hB vol hlk (hodgeStar B hB vol hkl x))
  simp only [LinearMap.BilinForm.exteriorStar_eq_hodgeStar_symm B hB, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply] at h
  rw [LinearMap.sesqVolume_def, LinearMap.BilinForm.sesqExteriorPower_eq_exteriorPower,
    ← LinearMap.BilinForm.discr_def, mul_smul] at h
  conv_rhs => rw [h]
  rw [smul_smul, mul_comm l k, ← mul_pow]
  simp

/-- **The Hodge star of the second argument of the wedge pairing**:
`B.discr vol * vol (x ∧ ⋆y) = ⟨x, y⟩`, where `⟨x, y⟩` is the form induced by `B`. For a form of
discriminant one this is the identity `vol (x ∧ ⋆y) = ⟨x, y⟩`. -/
@[simp↓]
theorem discr_mul_wedgePairing_hodgeStar (hkl : k + l = finrank R M) (x y : ⋀[R]^k M) :
    B.discr vol * wedgePairing vol hkl x (hodgeStar B hB vol hkl y) = B.exteriorPower k x y := by
  rw [← exteriorPower_hodgeStar_apply B hB, discr_mul_exteriorPower_hodgeStar_hodgeStar]

variable {B} in
/-- **Isometries commute with the Hodge star up to their determinant**: if `B (f x) (f y) = B x y`
for all `x` and `y`, then `⋆(⋀f x) = det f • ⋀f (⋆x)`. The form need not be symmetric. -/
theorem hodgeStar_map_of_isIsometry {f : M →ₗ[R] M} (hf : TauCeti.BilinForm.IsIsometry B f)
    (hkl : k + l = finrank R M) (x : ⋀[R]^k M) :
    hodgeStar B hB vol hkl (map k f x) =
      LinearMap.det f • map l f (hodgeStar B hB vol hkl x) := by
  -- The inverse of the Hodge star is the exterior operator, whose equivariance is known.
  have hstar : LinearMap.IsExteriorStar B vol hkl
      ((hodgeStar B hB vol hkl).symm : ⋀[R]^l M →ₗ[R] ⋀[R]^k M) :=
    LinearMap.isExteriorStar_iff_eq.mpr
      (LinearMap.BilinForm.exteriorStar_eq_hodgeStar_symm B hB vol hkl).symm
  have h := hstar.det_smul_map_similitude (hf.bijective_of_bijective hB).2 (1 : R)
    (fun x y ↦ by rw [hf.apply x y, one_smul]) (hodgeStar B hB vol hkl x)
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, one_pow, one_smul] at h
  rw [← h, map_smul, LinearEquiv.apply_symm_apply]

/-- **The Hodge star of the wedge of a part of a basis**. Let `b` be a basis of `M` indexed by
`Fin k ⊕ Fin l`, and let `c` be a family of `l` vectors with `B (c j) (b (inl i)) = 0` and
`B (c j) (b (inr i)) = δᵢⱼ`. Then the Hodge star of the wedge of the vectors `b (inl i)` is the
wedge of `c`, multiplied by the volume of the wedge of all the basis vectors. -/
theorem hodgeStar_ιMulti_basis_inl (b : Basis (Fin k ⊕ Fin l) R M) {c : Fin l → M}
    (hinl : ∀ i j, B (c j) (b (.inl i)) = 0)
    (hinr : ∀ i j, B (c j) (b (.inr i)) = if j = i then 1 else 0) (hkl : k + l = finrank R M) :
    hodgeStar B hB vol hkl (ιMulti R k (b ∘ Sum.inl)) =
      wedgePairing vol hkl (ιMulti R k (b ∘ Sum.inl)) (ιMulti R l (b ∘ Sum.inr)) •
        ιMulti R l c := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Module.subsingleton R (⋀[R]^l M)
    exact Subsingleton.elim _ _
  -- Order the basis `b` by listing the vectors `b (inl i)` first, and take its dual basis for `B`.
  let b' : Basis (Fin (k + l)) R M := b.reindex finSumFinEquiv
  have := LinearMap.IsPerfPair.of_bijective B hB
  let c' : Basis (Fin (k + l)) R M := B.leftDualBasis b'
  have hc' (i) : B (c' i) = b'.dualBasis i := b'.ext fun j ↦ by
    simp [c', Finsupp.single_apply, eq_comm]
  have hc (j : Fin l) : c' (Fin.natAdd k j) = c j := hB.injective <| b.ext fun x ↦ by
    rcases x with i | i <;> simp [hc', b', hinl, hinr, Finsupp.single_apply, eq_comm]
  let I : Set.powersetCard (Fin (k + l)) k :=
    Set.powersetCard.ofFinEmbEquiv (Fin.castAddOrderEmb l)
  let J : Set.powersetCard (Fin (k + l)) l := TauCeti.topBlock rfl
  have hIJ : (J : Finset (Fin (k + l)))ᶜ = I :=
    (congrArg Subtype.val (TauCeti.ofFinEmbEquiv_castLE_eq_compl_topBlock rfl)).symm
  have hJi (i : Fin l) : Set.powersetCard.ofFinEmbEquiv.symm J i = Fin.natAdd k i :=
    Fin.ext (TauCeti.val_ofFinEmbEquiv_symm_topBlock rfl i)
  have hI : b'.exteriorPower k I = ιMulti R k (b ∘ Sum.inl) := by
    simp [ιMulti_family, I, b', Function.comp_def]
  have hJ : b'.exteriorPower l J = ιMulti R l (b ∘ Sum.inr) := by
    simp [ιMulti_family, hJi, b', Function.comp_def]
  have hJc : c'.exteriorPower l J = ιMulti R l c := by
    simp [ιMulti_family, hJi, hc, Function.comp_def]
  have hdisj : Disjoint (I : Finset (Fin (k + l))) J := hIJ ▸ disjoint_compl_left
  have h := hodgeStar_basis_exteriorPower B hB vol hkl b' c' hc' I J hIJ
  have hvol := wedgePairing_basis_exteriorPower vol hkl b' I J
  rw [ite_eq_left hdisj, smul_eq_mul, mul_one, hI, hJ] at hvol
  rw [hI, hJc, ← smul_assoc] at h
  rw [h, hvol]

end exteriorPower

namespace TauCeti

open Matrix exteriorPower

variable (R : Type*) [CommRing R] [Nontrivial R] {n k l : ℕ}

/-- **The Hodge star of `Rⁿ`**: the `R`-linear equivalence `⋀ᵏ Rⁿ ≃ ⋀ˡ Rⁿ`, for `k + l = n`,
attached to the dot product and to the volume of the standard basis. -/
noncomputable def stdHodgeStar (hkl : k + l = n) : ⋀[R]^k (Fin n → R) ≃ₗ[R] ⋀[R]^l (Fin n → R) :=
  exteriorPower.hodgeStar (dotProductBilin R R)
    (dotProductBilin_isPerfPair R (Fin n)).bijective_left
    (Pi.basisFun R (Fin n)).exteriorPowerFinrankEquiv (hkl.trans (finrank_fin_fun R).symm)

/-- `stdHodgeStar` is Mathlib's Hodge star for the dot product and the trivialisation of the top
exterior power given by the standard basis. -/
theorem stdHodgeStar_def (hkl : k + l = n) :
    stdHodgeStar R hkl = exteriorPower.hodgeStar (dotProductBilin R R)
      (dotProductBilin_isPerfPair R (Fin n)).bijective_left
      (Pi.basisFun R (Fin n)).exteriorPowerFinrankEquiv (hkl.trans (finrank_fin_fun R).symm) :=
  (rfl)

omit [Nontrivial R] in
/-- The dot product has discriminant one with respect to the volume of the standard basis. -/
@[simp]
theorem discr_dotProductBilin {ι : Type*} [Fintype ι] [LinearOrder ι] :
    LinearMap.BilinForm.discr (dotProductBilin R R)
      (Pi.basisFun R ι).exteriorPowerFinrankEquiv = 1 := by
  nontriviality R
  have h := LinearMap.BilinForm.discr_mul_vol_topVector_mul_vol_topVector (dotProductBilin R R)
    (Pi.basisFun R ι).exteriorPowerFinrankEquiv (Pi.basisFun R ι)
    (Pi.basisFun R ι) fun i ↦ (Pi.basisFun R ι).ext fun j ↦ by
      simp [Pi.single_apply, eq_comm]
  simpa using h

/-- **The Hodge star of `Rⁿ` on wedges of standard basis vectors**: `⋆e_I = ± e_J` for `J` the
complement of `I`, where the sign is that of the permutation listing `I` first and then `J`, each
in increasing order. -/
theorem stdHodgeStar_basis_exteriorPower (hkl : k + l = n) (I : Set.powersetCard (Fin n) k)
    (J : Set.powersetCard (Fin n) l) (hIJ : (J : Finset (Fin n))ᶜ = I) :
    stdHodgeStar R hkl ((Pi.basisFun R (Fin n)).exteriorPower k I) =
      Set.powersetCard.sign I • (Pi.basisFun R (Fin n)).exteriorPower l J := by
  rw [stdHodgeStar_def, hodgeStar_basis_exteriorPower _ _ _ _ (Pi.basisFun R (Fin n))
    (Pi.basisFun R (Fin n)) (fun i ↦ (Pi.basisFun R (Fin n)).ext fun j ↦ by
      simp [Pi.single_apply, eq_comm]) I J hIJ]
  simp

/-- **The square of the Hodge star of `Rⁿ`** is `(-1) ^ (k * l)` on `⋀ᵏ Rⁿ`, for `k + l = n`. -/
@[simp]
theorem stdHodgeStar_stdHodgeStar (hkl : k + l = n) (hlk : l + k = n) (x : ⋀[R]^k (Fin n → R)) :
    stdHodgeStar R hlk (stdHodgeStar R hkl x) = (-1 : R) ^ (k * l) • x := by
  have h := discr_smul_hodgeStar_hodgeStar (dotProductBilin R R)
    (dotProductBilin_isPerfPair R (Fin n)).bijective_left
    (Pi.basisFun R (Fin n)).exteriorPowerFinrankEquiv isSymm_dotProductBilin
    (hkl.trans (finrank_fin_fun R).symm) (hlk.trans (finrank_fin_fun R).symm) x
  rwa [discr_dotProductBilin, one_smul] at h

/-- **The characterization of the Hodge star of `Rⁿ`**: `vol (α ∧ ⋆β) = ⟨α, β⟩`, where `⟨·, ·⟩` is
the bilinear form induced by the dot product on `⋀ᵏ Rⁿ` and `vol` is the trivialisation of `⋀ⁿ Rⁿ`
that sends the wedge of the standard basis to `1`. -/
@[simp↓]
theorem wedgePairing_stdHodgeStar (hkl : k + l = n) (x y : ⋀[R]^k (Fin n → R)) :
    wedgePairing (Pi.basisFun R (Fin n)).exteriorPowerFinrankEquiv
        (hkl.trans (finrank_fin_fun R).symm) x (stdHodgeStar R hkl y) =
      LinearMap.BilinForm.exteriorPower (dotProductBilin R R) k x y := by
  rw [← discr_mul_wedgePairing_hodgeStar (dotProductBilin R R)
    (dotProductBilin_isPerfPair R (Fin n)).bijective_left
    (Pi.basisFun R (Fin n)).exteriorPowerFinrankEquiv, discr_dotProductBilin, one_mul,
    stdHodgeStar_def]

end TauCeti
