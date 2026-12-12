/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Congruence
import Mathlib.Algebra.CharP.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.ExteriorPower.Square
import TauCeti.LinearAlgebra.Matrix.Pfaffian.DividedPower

/-!
# Pfaffian of an exterior two-form

For a finite free module `M` over a commutative ring `R`, `ω : ⋀[R]^2 M` induces an alternating
bilinear form `exteriorPower.toDualBilin ω` on `Module.Dual R M`, coordinate matrices
`b.toAlternatingMatrix ω` with Pfaffian `b.pfaffian ω`, and the basis-independent top form
`exteriorPower.pfaffian ω : ⋀[R]^(Module.finrank R M) M`. Main results include
`pow_coe_eq_factorial_smul_pfaffian`, `toDualBilin_nondegenerate_iff_pfaffian_ne_zero`,
`pow_coe_eq_zero_of_ringChar_le`, and the characteristic-`2` witness
`exists_nondegenerate_pfaffian_ne_zero_and_pow_two_eq_zero`.
-/

public section

open scoped Matrix TensorProduct

namespace exteriorPower

section DualBilin

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The alternating bilinear form on `Module.Dual R M` induced by an exterior two-form
`ω : ⋀[R]^2 M` via the canonical pairing `pairingDual R M 2`. -/
@[expose] noncomputable def toDualBilin (ω : ⋀[R]^2 M) : LinearMap.BilinForm R (Module.Dual R M) :=
  LinearMap.mk₂ R (fun φ ψ ↦ pairingDual R M 2 (ιMulti R 2 ![φ, ψ]) ω)
    (fun φ₁ φ₂ ψ ↦ by simp [ιMulti_two_add_left])
    (fun c φ ψ ↦ by simp [ιMulti_two_smul_left])
    (fun φ ψ₁ ψ₂ ↦ by simp [ιMulti_two_add_right])
    (fun c φ ψ ↦ by simp [ιMulti_two_smul_right])

/-- Evaluating `toDualBilin` on a pure bivector `u ∧ v`. -/
@[simp] theorem toDualBilin_ιMulti_two (u v : M) (φ ψ : Module.Dual R M) :
    toDualBilin (ιMulti R 2 ![u, v]) φ ψ = φ u * ψ v - ψ u * φ v := by
  simp [toDualBilin, pairingDual_ιMulti_ιMulti, Matrix.det_fin_two, mul_comm]

/-- `toDualBilin ω` vanishes on the diagonal. -/
@[simp] theorem toDualBilin_self (ω : ⋀[R]^2 M) (φ : Module.Dual R M) :
    toDualBilin ω φ φ = 0 := by simp [toDualBilin, ιMulti_two_self]

/-- `toDualBilin ω` is skew-symmetric. -/
theorem toDualBilin_swap (ω : ⋀[R]^2 M) (φ ψ : Module.Dual R M) :
    toDualBilin ω ψ φ = -toDualBilin ω φ ψ := by
  rw [toDualBilin, LinearMap.mk₂_apply, ιMulti_two_swap, map_neg, LinearMap.neg_apply]; rfl

/-- `toDualBilin ω` is alternating (`IsAlt`). -/
theorem toDualBilin_isAlt (ω : ⋀[R]^2 M) : (toDualBilin ω).IsAlt := toDualBilin_self ω

/-- `toDualBilin` sends `0` to `0`. -/
@[simp] theorem toDualBilin_zero : toDualBilin (0 : ⋀[R]^2 M) = 0 := by ext; simp [toDualBilin]

/-- `toDualBilin` is additive in the two-form. -/
@[simp] theorem toDualBilin_add (ω₁ ω₂ : ⋀[R]^2 M) :
    toDualBilin (ω₁ + ω₂) = toDualBilin ω₁ + toDualBilin ω₂ := by ext; simp [toDualBilin]

/-- `toDualBilin` is `R`-homogeneous in the two-form. -/
@[simp] theorem toDualBilin_smul (c : R) (ω : ⋀[R]^2 M) :
    toDualBilin (c • ω) = c • toDualBilin ω := by ext; simp [toDualBilin]

/-- Naturality of `toDualBilin` under `exteriorPower.map 2 f`. -/
theorem toDualBilin_map (f : M →ₗ[R] N) (ω : ⋀[R]^2 M) :
    toDualBilin (map 2 f ω) = (toDualBilin ω).comp f.dualMap f.dualMap := by
  ext φ ψ
  have h : (pairingDual R N 2 (ιMulti R 2 ![φ, ψ])).comp (map 2 f) =
      pairingDual R M 2 (ιMulti R 2 ![f.dualMap φ, f.dualMap ψ]) :=
    linearMap_ext_ιMulti_two fun u v ↦ by simp [pairingDual_ιMulti_ιMulti, Matrix.det_fin_two]
  simpa [toDualBilin] using LinearMap.congr_fun h ω

end DualBilin

end exteriorPower

namespace Module.Basis

variable {R M N ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The alternating matrix of an exterior two-form `ω : ⋀[R]^2 M` relative to a basis `b`. -/
@[expose] noncomputable def toAlternatingMatrix (b : Module.Basis ι R M) (ω : ⋀[R]^2 M) :
    Matrix ι ι R :=
  Matrix.of fun i j ↦ exteriorPower.toDualBilin ω (b.coord i) (b.coord j)

/-- Entry `(i, j)` of `b.toAlternatingMatrix ω`. -/
@[simp] theorem toAlternatingMatrix_apply (b : Module.Basis ι R M) (ω : ⋀[R]^2 M) (i j : ι) :
    b.toAlternatingMatrix ω i j = exteriorPower.toDualBilin ω (b.coord i) (b.coord j) := rfl

/-- Alternating matrix of a pure bivector `u ∧ v`. -/
theorem toAlternatingMatrix_ιMulti_two (b : Module.Basis ι R M) (u v : M) (i j : ι) :
    b.toAlternatingMatrix (exteriorPower.ιMulti R 2 ![u, v]) i j =
      b.coord i u * b.coord j v - b.coord j u * b.coord i v :=
  exteriorPower.toDualBilin_ιMulti_two u v _ _

/-- `b.toAlternatingMatrix ω` has zero diagonal. -/
theorem toAlternatingMatrix_diag (b : Module.Basis ι R M) (ω : ⋀[R]^2 M) (i : ι) :
    b.toAlternatingMatrix ω i i = 0 := exteriorPower.toDualBilin_self ω _

/-- `b.toAlternatingMatrix ω` is skew-symmetric. -/
@[simp] theorem toAlternatingMatrix_transpose (b : Module.Basis ι R M) (ω : ⋀[R]^2 M) :
    (b.toAlternatingMatrix ω)ᵀ = -b.toAlternatingMatrix ω := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, toAlternatingMatrix_apply,
    toAlternatingMatrix_apply, exteriorPower.toDualBilin_swap]

/-- `toAlternatingMatrix` is additive in the two-form. -/
@[simp] theorem toAlternatingMatrix_add (b : Module.Basis ι R M) (ω₁ ω₂ : ⋀[R]^2 M) :
    b.toAlternatingMatrix (ω₁ + ω₂) = b.toAlternatingMatrix ω₁ + b.toAlternatingMatrix ω₂ := by
  ext; simp

/-- `toAlternatingMatrix` is `R`-homogeneous in the two-form. -/
@[simp] theorem toAlternatingMatrix_smul (b : Module.Basis ι R M) (c : R) (ω : ⋀[R]^2 M) :
    b.toAlternatingMatrix (c • ω) = c • b.toAlternatingMatrix ω := by ext; simp

/-- The matrix of `exteriorPower.toDualBilin ω` in `b.dualBasis` is `b.toAlternatingMatrix ω`. -/
theorem toMatrix_dualBasis_toDualBilin [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M)
    (ω : ⋀[R]^2 M) :
    LinearMap.BilinForm.toMatrix b.dualBasis (exteriorPower.toDualBilin ω) =
      b.toAlternatingMatrix ω := by
  ext; simp [LinearMap.BilinForm.toMatrix_apply, Module.Basis.coe_dualBasis]

private lemma sum_toAlternatingMatrix_smul_ιMulti_lt [LinearOrder ι] [Fintype ι]
    (b : Module.Basis ι R M) {u v : ι} (huv : u < v) :
    ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 < p.2),
        b.toAlternatingMatrix (exteriorPower.ιMulti R 2 ![b u, b v]) p.1 p.2 •
          exteriorPower.ιMulti R 2 ![b p.1, b p.2] = exteriorPower.ιMulti R 2 ![b u, b v] := by
  rw [Finset.sum_eq_single (u, v)]
  · simp [Module.Basis.coord_apply, huv.ne]
  · rintro ⟨a, c⟩ hac hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hac
    by_cases hc : c = u
    · have ha : a ≠ v := ((hac.trans_eq hc).trans huv).ne
      simp [Module.Basis.coord_apply, hc, ha, (hac.trans_eq hc).ne]
    · by_cases ha : a = u
      · have hcv : c ≠ v := fun h ↦ hne (Prod.ext ha h)
        simp [Module.Basis.coord_apply, ha, hc, hcv]
      · simp [Module.Basis.coord_apply, ha, hc]
  · exact fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), huv⟩) h

/-- Expanding an exterior two-form `ω` in the basis `b i ∧ b j` (`i < j`). -/
theorem sum_toAlternatingMatrix_smul_ιMulti [LinearOrder ι] [Fintype ι]
    (b : Module.Basis ι R M) (ω : ⋀[R]^2 M) :
    ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 < p.2),
        b.toAlternatingMatrix ω p.1 p.2 • exteriorPower.ιMulti R 2 ![b p.1, b p.2] = ω := by
  let L : ⋀[R]^2 M →ₗ[R] ⋀[R]^2 M :=
    ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 < p.2),
      let ψ := exteriorPower.pairingDual R M 2
        (exteriorPower.ιMulti R 2 ![b.coord p.1, b.coord p.2])
      ψ.smulRight (exteriorPower.ιMulti R 2 ![b p.1, b p.2])
  have hL : L = LinearMap.id := exteriorPower.linearMap_ext <| b.ext_alternating fun w hw ↦ by
    have hw01 : w 0 ≠ w 1 := hw.ne (by decide)
    have hbw : (fun i ↦ b (w i)) = ![b (w 0), b (w 1)] := by ext i; fin_cases i <;> rfl
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.id_apply, hbw,
      L, LinearMap.sum_apply, LinearMap.smulRight_apply]
    rcases hw01.lt_or_gt with h | h
    · simpa [toAlternatingMatrix, exteriorPower.toDualBilin] using
        sum_toAlternatingMatrix_smul_ιMulti_lt b h
    · rw [exteriorPower.ιMulti_two_swap]
      simp_rw [map_neg, neg_smul, Finset.sum_neg_distrib]
      congr 1
      simpa [L, exteriorPower.toDualBilin, toAlternatingMatrix] using
        sum_toAlternatingMatrix_smul_ιMulti_lt b h
  simpa [L, exteriorPower.toDualBilin] using LinearMap.congr_fun hL ω

private theorem toMatrix_dualMap [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι R M) (c : Module.Basis κ R N) (f : M →ₗ[R] N) :
    LinearMap.toMatrix c.dualBasis b.dualBasis f.dualMap = (LinearMap.toMatrix b c f)ᵀ := by
  ext i j
  rw [LinearMap.toMatrix_apply, b.dualBasis_repr, LinearMap.dualMap_apply, c.dualBasis_apply,
    Matrix.transpose_apply, LinearMap.toMatrix_apply]

/-- Transformation of `toAlternatingMatrix` under a linear map `f`. -/
theorem toAlternatingMatrix_map [Fintype ι] [DecidableEq ι] [Finite κ]
    (b : Module.Basis ι R M) (c : Module.Basis κ R N) (f : M →ₗ[R] N) (ω : ⋀[R]^2 M) :
    c.toAlternatingMatrix (exteriorPower.map 2 f ω) =
      LinearMap.toMatrix b c f * b.toAlternatingMatrix ω * (LinearMap.toMatrix b c f)ᵀ := by
  classical
  let := Fintype.ofFinite κ
  rw [← toMatrix_dualBasis_toDualBilin, exteriorPower.toDualBilin_map,
    LinearMap.BilinForm.toMatrix_comp (b := b.dualBasis), toMatrix_dualMap,
    Matrix.transpose_transpose, toMatrix_dualBasis_toDualBilin]

/-- The Pfaffian of an exterior two-form `ω : ⋀[R]^2 M` relative to a finite linearly ordered
basis `b`. -/
@[expose] noncomputable def pfaffian [LinearOrder ι] [Fintype ι] (b : Module.Basis ι R M)
    (ω : ⋀[R]^2 M) : R :=
  (b.toAlternatingMatrix ω).pfaffian

/-- Scaling behavior of `b.pfaffian`. -/
theorem pfaffian_smul [LinearOrder ι] [Fintype ι] (b : Module.Basis ι R M) (c : R)
    (ω : ⋀[R]^2 M) : b.pfaffian (c • ω) = c ^ (Fintype.card ι / 2) * b.pfaffian ω := by
  simp [pfaffian, Matrix.pfaffian_smul]

/-- Functoriality of `Module.Basis.pfaffian` under a linear map `f : M →ₗ[R] N`. -/
theorem pfaffian_map [LinearOrder ι] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (c : Module.Basis ι R N) (f : M →ₗ[R] N) (ω : ⋀[R]^2 M) :
    c.pfaffian (exteriorPower.map 2 f ω) = (LinearMap.toMatrix b c f).det * b.pfaffian ω := by
  rw [pfaffian, toAlternatingMatrix_map b c f ω]
  exact Matrix.pfaffian_mul_mul_transpose _ _ (b.toAlternatingMatrix_transpose ω)
    (b.toAlternatingMatrix_diag ω)

private theorem topVector_eq_ιMulti_orderIso [Nontrivial R] [LinearOrder ι] [Fintype ι]
    (b : Module.Basis ι R M) (e : Fin (Module.finrank R M) ≃o ι) :
    b.topVector = exteriorPower.ιMulti R (Module.finrank R M) (b ∘ e) := by
  set s : Set.powersetCard ι (Module.finrank R M) :=
    ⟨Finset.univ, by simp [Module.finrank_eq_card_basis b]⟩
  have he : Set.powersetCard.ofFinEmbEquiv.symm s = e.toOrderEmbedding := by
    refine OrderEmbedding.eq_of_range_eq ?_
    ext i
    simpa [s] using
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).2 (Finset.mem_univ i)
  rw [← b.topVector_eq_exteriorPower s, exteriorPower.basis_apply, exteriorPower.ιMulti_family, he]
  rfl

private lemma pfaffian_reindex_orderIso [LinearOrder ι] [Fintype ι]
    (b : Module.Basis ι R M) (e : Fin (Module.finrank R M) ≃o ι) (ω : ⋀[R]^2 M) :
    (b.reindex e.symm.toEquiv).pfaffian ω = b.pfaffian ω := by
  have hm : (b.reindex e.symm.toEquiv).toAlternatingMatrix ω =
      (b.toAlternatingMatrix ω).submatrix e e := by
    ext i j
    simp only [toAlternatingMatrix_apply, Matrix.submatrix_apply]
    rw [show (b.reindex e.symm.toEquiv).coord i = b.coord (e i) from by ext x; simp,
      show (b.reindex e.symm.toEquiv).coord j = b.coord (e j) from by ext x; simp]
  rw [pfaffian, hm, Matrix.pfaffian_submatrix_orderIso, pfaffian]

/-- Independence of `b.pfaffian ω • b.topVector` on the choice of basis `b`. -/
theorem pfaffian_smul_topVector_eq [Nontrivial R] [LinearOrder ι] [Fintype ι]
    [LinearOrder κ] [Fintype κ] (b : Module.Basis ι R M) (c : Module.Basis κ R M)
    (ω : ⋀[R]^2 M) : b.pfaffian ω • b.topVector = c.pfaffian ω • c.topVector := by
  classical
  let eb := Fintype.orderIsoFinOfCardEq ι (Module.finrank_eq_card_basis b).symm
  let ec := Fintype.orderIsoFinOfCardEq κ (Module.finrank_eq_card_basis c).symm
  let b' := b.reindex eb.symm.toEquiv; let c' := c.reindex ec.symm.toEquiv
  have hpf := pfaffian_map b' c' LinearMap.id ω
  rw [exteriorPower.map_id, LinearMap.id_apply] at hpf
  have htop : b.topVector = (LinearMap.toMatrix b' c' LinearMap.id).det • c.topVector := by
    rw [b.topVector_eq_ιMulti_orderIso eb, c.topVector_eq_ιMulti_orderIso ec]
    have hcoe : (⇑b ∘ ⇑eb) = ⇑b' := funext fun j ↦ by simp [b']
    have hcoe2 : (⇑c ∘ ⇑ec) = ⇑c' := funext fun i ↦ by simp [c']
    have hrep : (b ∘ eb) =
        fun j ↦ ∑ i, (LinearMap.toMatrix b' c' LinearMap.id)ᵀ j i • (c ∘ ec) i := by
      rw [hcoe, hcoe2]; funext j; rw [← c'.sum_repr (b' j)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, LinearMap.id_apply]
    rw [hrep, exteriorPower.ιMulti_sum_smul, Matrix.det_transpose]
  rw [htop, smul_smul, ← pfaffian_reindex_orderIso c ec ω, hpf,
    pfaffian_reindex_orderIso b eb ω, mul_comm]

end Module.Basis

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The canonical basis-independent Pfaffian of an exterior two-form `ω : ⋀[R]^2 M` on a finite
free module, valued in the top exterior power `⋀[R]^(Module.finrank R M) M`. -/
noncomputable def pfaffian [Module.Free R M] [Module.Finite R M] (ω : ⋀[R]^2 M) :
    ⋀[R]^(Module.finrank R M) M := by
  classical
  exact if _ : Nontrivial R then (Module.finBasis R M).pfaffian ω • (Module.finBasis R M).topVector
  else 0

/-- Expansion of `exteriorPower.pfaffian ω` in any finite linearly ordered basis `b`. -/
theorem pfaffian_eq_basis [Module.Free R M] [Module.Finite R M] [Nontrivial R]
    {ι : Type*} [LinearOrder ι] [Fintype ι] (b : Module.Basis ι R M) (ω : ⋀[R]^2 M) :
    pfaffian ω = b.pfaffian ω • b.topVector := by
  classical
  rw [pfaffian]; split_ifs
  exact (Module.finBasis R M).pfaffian_smul_topVector_eq b ω

/-- The top-degree coordinate of `exteriorPower.pfaffian ω` in a basis `b` is `b.pfaffian ω`. -/
@[simp] theorem _root_.Module.Basis.exteriorPowerFinrankEquiv_pfaffian [Module.Free R M]
    [Module.Finite R M] [Nontrivial R] {ι : Type*} [LinearOrder ι] [Fintype ι]
    (b : Module.Basis ι R M) (ω : ⋀[R]^2 M) :
    b.exteriorPowerFinrankEquiv (pfaffian ω) = b.pfaffian ω := by
  rw [pfaffian_eq_basis b ω, map_smul, b.exteriorPowerFinrankEquiv_apply_topVector,
    smul_eq_mul, mul_one]

private lemma eq_of_subsingleton_exteriorPower [Subsingleton R] (k : ℕ) (x y : ⋀[R]^k M) :
    x = y :=
  Subtype.ext (@Subsingleton.elim _ (Module.subsingleton R _) _ _)

/-- The Pfaffian of an exterior two-form vanishes in odd rank. -/
theorem pfaffian_eq_zero_of_odd_finrank [Module.Free R M] [Module.Finite R M]
    (h : Odd (Module.finrank R M)) (ω : ⋀[R]^2 M) : pfaffian ω = 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact eq_of_subsingleton_exteriorPower _ _ _
  · let b := Module.finBasis R M
    rw [pfaffian_eq_basis b ω, Module.Basis.pfaffian,
      Matrix.pfaffian_eq_zero_of_odd_card _ (by simpa using h), zero_smul]

/-- Scaling behavior of `exteriorPower.pfaffian`. -/
theorem pfaffian_smul [Module.Free R M] [Module.Finite R M] (c : R) (ω : ⋀[R]^2 M) :
    pfaffian (c • ω) = c ^ (Module.finrank R M / 2) • pfaffian ω := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact eq_of_subsingleton_exteriorPower _ _ _
  · let b := Module.finBasis R M
    rw [pfaffian_eq_basis b (c • ω), pfaffian_eq_basis b ω, b.pfaffian_smul,
      Fintype.card_fin, smul_smul]

/-- Effect of an endomorphism `f` on `exteriorPower.pfaffian`. -/
theorem pfaffian_map [Module.Free R M] [Module.Finite R M] (f : M →ₗ[R] M) (ω : ⋀[R]^2 M) :
    pfaffian (map 2 f ω) = f.det • pfaffian ω := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact eq_of_subsingleton_exteriorPower _ _ _
  · let b := Module.finBasis R M
    rw [pfaffian_eq_basis b (map 2 f ω), pfaffian_eq_basis b ω,
      b.pfaffian_map b f ω, ← LinearMap.det_toMatrix b f, smul_smul]

/-- Compatibility of `exteriorPower.pfaffian` with `exteriorPower.map` in top degree. -/
theorem pfaffian_map_eq_map_pfaffian [Module.Free R M] [Module.Finite R M] (f : M →ₗ[R] M)
    (ω : ⋀[R]^2 M) : pfaffian (map 2 f ω) = map (Module.finrank R M) f (pfaffian ω) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact eq_of_subsingleton_exteriorPower _ _ _
  · let b := Module.finBasis R M
    apply b.exteriorPowerTopEquiv.injective
    rw [b.exteriorPowerTopEquiv_map, pfaffian_map, map_smul, smul_eq_mul]

private lemma prod_list_ofFn_finCongr {α : Type*} [Monoid α] {n m : ℕ} (h : n = m)
    (g : Fin m → α) : (List.ofFn fun i : Fin n ↦ g (finCongr h i)).prod = (List.ofFn g).prod := by
  cases h; rfl

private lemma toAlternatingMatrix_baseChange [Module.Free R M] [Module.Finite R M]
    (A : Type*) [CommRing A] [Algebra R A] [Nontrivial A] (ω : ⋀[R]^2 M) :
    let _ : Nontrivial R := RingHom.domain_nontrivial (algebraMap R A)
    let b := Module.finBasis R M
    let bA := b.baseChange A
    bA.toAlternatingMatrix (baseChangeEquiv R M A 2 (1 ⊗ₜ[R] ω)) =
      (b.toAlternatingMatrix ω).map (algebraMap R A) := by
  intro _ b bA
  ext i j
  let lhs : ⋀[R]^2 M →ₗ[R] A :=
    { toFun := fun x ↦ bA.toAlternatingMatrix (baseChangeEquiv R M A 2 (1 ⊗ₜ[R] x)) i j
      map_add' := fun x y ↦ by simp [TensorProduct.tmul_add]
      map_smul' := fun r x ↦ by simp [TensorProduct.tmul_smul, ← algebraMap_smul A] }
  let rhs : ⋀[R]^2 M →ₗ[R] A :=
    (Algebra.linearMap R A).comp (pairingDual R M 2 (ιMulti R 2 ![b.coord i, b.coord j]))
  have hL : lhs = rhs := linearMap_ext_ιMulti_two fun u v ↦ by
    have hbc : baseChangeEquiv R M A 2 (1 ⊗ₜ[R] ιMulti R 2 ![u, v]) =
        ιMulti A 2 ![1 ⊗ₜ[R] u, 1 ⊗ₜ[R] v] := by
      rw [baseChangeEquiv_tmul_ιMulti, one_smul]; congr 1; ext t; fin_cases t <;> rfl
    simp [lhs, rhs, hbc, bA, Module.Basis.coord_apply, toDualBilin, pairingDual_ιMulti_ιMulti,
      Matrix.det_fin_two, Algebra.smul_def, mul_comm]
  simpa [lhs, rhs, toDualBilin] using LinearMap.congr_fun hL ω

/-- Base-change compatibility of `exteriorPower.pfaffian` along `R →+* A`. -/
theorem pfaffian_baseChange [Module.Free R M] [Module.Finite R M]
    (A : Type*) [CommRing A] [Algebra R A] (ω : ⋀[R]^2 M) :
    ExteriorAlgebra.baseChangeEquiv R M A (1 ⊗ₜ[R] (pfaffian ω : ExteriorAlgebra R M)) =
      (pfaffian (baseChangeEquiv R M A 2 (1 ⊗ₜ[R] ω)) : ExteriorAlgebra A (A ⊗[R] M)) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact @Subsingleton.elim _ (Module.subsingleton A _) _ _
  · have : Nontrivial R := RingHom.domain_nontrivial (algebraMap R A)
    let b := Module.finBasis R M; let bA := b.baseChange A
    have hfin : Module.finrank A (A ⊗[R] M) = Module.finrank R M :=
      (Module.finrank_eq_card_basis bA).trans (Fintype.card_fin _)
    have hpf : bA.pfaffian (baseChangeEquiv R M A 2 (1 ⊗ₜ[R] ω)) =
        algebraMap R A (b.pfaffian ω) := by
      rw [Module.Basis.pfaffian, toAlternatingMatrix_baseChange A ω, Matrix.pfaffian_map,
        Module.Basis.pfaffian]
    have htop : (bA.topVector : ExteriorAlgebra A (A ⊗[R] M)) =
        ExteriorAlgebra.baseChangeEquiv R M A (1 ⊗ₜ[R] (b.topVector : ExteriorAlgebra R M)) := by
      rw [← TauCeti.exteriorPower.coe_baseChangeEquiv_tmul, b.topVector_eq_ιMulti rfl,
        baseChangeEquiv_tmul_ιMulti, one_smul, bA.topVector_eq_ιMulti hfin, ιMulti_apply_coe,
        ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply]
      simp only [Function.comp_apply]
      rw [prod_list_ofFn_finCongr hfin (fun i ↦ ExteriorAlgebra.ι A (bA i)),
        prod_list_ofFn_finCongr rfl (fun i ↦ ExteriorAlgebra.ι A (1 ⊗ₜ[R] b i))]
      simp [bA]
    rw [pfaffian_eq_basis b ω, pfaffian_eq_basis bA _, Submodule.coe_smul, Submodule.coe_smul,
      TensorProduct.tmul_smul, ← algebraMap_smul A, map_smul, hpf, htop]

/-- For even rank `r`, the `(r/2)`-th exterior power of `ω` equals `(r/2)! • pfaffian ω`. -/
theorem pow_coe_eq_factorial_smul_pfaffian [Module.Free R M] [Module.Finite R M]
    (heven : Even (Module.finrank R M)) (ω : ⋀[R]^2 M) :
    (ω : ExteriorAlgebra R M) ^ (Module.finrank R M / 2) =
      (Module.finrank R M / 2).factorial • (pfaffian ω : ExteriorAlgebra R M) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact @Subsingleton.elim _ (Module.subsingleton R _) _ _
  · obtain ⟨k, hk⟩ := heven
    have hfin : Module.finrank R M = 2 * k := by omega
    rw [show Module.finrank R M / 2 = k by omega]
    let b := Module.finBasisOfFinrankEq R M hfin
    have hsum := congrArg Subtype.val (b.sum_toAlternatingMatrix_smul_ιMulti ω)
    simp only [Submodule.coe_sum, SetLike.val_smul, ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero,
      List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, Fin.succ_zero_eq_one,
      Matrix.cons_val_one] at hsum
    conv_lhs => rw [← hsum]
    have h1 := ExteriorAlgebra.ι_add_mul_swap (R := R) (M := M)
    have h2 := ExteriorAlgebra.ι_sq_zero (R := R) (M := M)
    rw [← TauCeti.factorial_smul_pairDividedPower (fun i j ↦ h1 (b i) (b j))
          (fun i ↦ h2 (b i)) (fun p ↦ b.toAlternatingMatrix ω p.1 p.2) _ k,
      TauCeti.pairDividedPower_eq_pfaffian_smul_prod_ofFn (fun i j ↦ h1 (b i) (b j))
        (fun i ↦ h2 (b i)) (b.toAlternatingMatrix ω), pfaffian_eq_basis b ω, Submodule.coe_smul,
      b.topVector_eq_ιMulti hfin, ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
    simp only [Function.comp_apply]
    rw [prod_list_ofFn_finCongr hfin (fun i ↦ ExteriorAlgebra.ι R (b i)), smul_comm]
    simp [Module.Basis.pfaffian]

/-- Over a domain, `toDualBilin ω` is nondegenerate if and only if `pfaffian ω ≠ 0`. -/
theorem toDualBilin_nondegenerate_iff_pfaffian_ne_zero [IsDomain R] [Module.Free R M]
    [Module.Finite R M] (ω : ⋀[R]^2 M) : (toDualBilin ω).Nondegenerate ↔ pfaffian ω ≠ 0 := by
  let b := Module.finBasis R M
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b.dualBasis,
    b.toMatrix_dualBasis_toDualBilin ω, ← Matrix.pfaffian_ne_zero_iff_det_ne_zero _
      (b.toAlternatingMatrix_transpose ω) (b.toAlternatingMatrix_diag ω),
    ← Module.Basis.pfaffian, ← b.exteriorPowerFinrankEquiv_pfaffian ω]
  exact b.exteriorPowerFinrankEquiv.map_ne_zero_iff

/-- When `(r/2)! ≠ 0` over a domain, `ω ^ (r/2) ≠ 0` is equivalent to `pfaffian ω ≠ 0`. -/
theorem pow_coe_ne_zero_iff [IsDomain R] [Module.Free R M] [Module.Finite R M]
    (heven : Even (Module.finrank R M))
    (hfac : ((Module.finrank R M / 2).factorial : R) ≠ 0) (ω : ⋀[R]^2 M) :
    (ω : ExteriorAlgebra R M) ^ (Module.finrank R M / 2) ≠ 0 ↔ pfaffian ω ≠ 0 := by
  rw [pow_coe_eq_factorial_smul_pfaffian heven ω, ← Nat.cast_smul_eq_nsmul R,
    ← Submodule.coe_smul, ne_eq, ne_eq, Submodule.coe_eq_zero]
  let b := Module.finBasis R M
  rw [← b.exteriorPowerFinrankEquiv.map_eq_zero_iff (x := _ • pfaffian ω),
    ← b.exteriorPowerFinrankEquiv.map_eq_zero_iff (x := pfaffian ω),
    map_smul, smul_eq_mul, mul_eq_zero, or_iff_right hfac]

/-- When `(r/2)! ≠ 0` over a domain, `ω ^ (r/2) ≠ 0` characterizes nondegeneracy of `ω`. -/
theorem pow_coe_ne_zero_iff_nondegenerate [IsDomain R] [Module.Free R M] [Module.Finite R M]
    (heven : Even (Module.finrank R M))
    (hfac : ((Module.finrank R M / 2).factorial : R) ≠ 0) (ω : ⋀[R]^2 M) :
    (ω : ExteriorAlgebra R M) ^ (Module.finrank R M / 2) ≠ 0 ↔ (toDualBilin ω).Nondegenerate :=
  (pow_coe_ne_zero_iff heven hfac ω).trans (toDualBilin_nondegenerate_iff_pfaffian_ne_zero ω).symm

/-- In positive characteristic `≤ r / 2`, every two-form satisfies `ω ^ (r / 2) = 0`. -/
theorem pow_coe_eq_zero_of_ringChar_le [Module.Free R M] [Module.Finite R M]
    (heven : Even (Module.finrank R M)) (hpos : 0 < ringChar R)
    (hle : ringChar R ≤ Module.finrank R M / 2) (ω : ⋀[R]^2 M) :
    (ω : ExteriorAlgebra R M) ^ (Module.finrank R M / 2) = 0 := by
  rw [pow_coe_eq_factorial_smul_pfaffian heven ω, ← Nat.cast_smul_eq_nsmul R,
    (ringChar.spec R _).mpr (Nat.dvd_factorial hpos hle), zero_smul]

/-- In characteristic `2` and rank `4`, `e₀ ∧ e₁ + e₂ ∧ e₃` is nondegenerate with `σ ^ 2 = 0`. -/
theorem exists_nondegenerate_pfaffian_ne_zero_and_pow_two_eq_zero [IsDomain R] [CharP R 2] :
    ∃ σ : ⋀[R]^2 (Fin 4 → R), (toDualBilin σ).Nondegenerate ∧ pfaffian σ ≠ 0 ∧
      (σ : ExteriorAlgebra R (Fin 4 → R)) ^ 2 = 0 := by
  let b := Pi.basisFun R (Fin 4)
  let σ : ⋀[R]^2 (Fin 4 → R) := ιMulti R 2 ![b 0, b 1] + ιMulti R 2 ![b 2, b 3]
  have hb : b.pfaffian σ = 1 := by
    rw [Module.Basis.pfaffian, Matrix.pfaffian_fin_four]
    simp [σ, Module.Basis.coord_apply, b]
  have hnz : pfaffian σ ≠ 0 := by
    intro h
    have h1 : b.pfaffian σ = 0 := by simpa [h] using (b.exteriorPowerFinrankEquiv_pfaffian σ).symm
    exact one_ne_zero (hb.symm.trans h1)
  refine ⟨σ, (toDualBilin_nondegenerate_iff_pfaffian_ne_zero σ).mpr hnz, hnz, ?_⟩
  have hfin : Module.finrank R (Fin 4 → R) = 4 := Module.finrank_fin_fun R
  have hpow := pow_coe_eq_zero_of_ringChar_le (by rw [hfin]; exact ⟨2, rfl⟩)
    (by rw [ringChar.eq R 2]; norm_num) (by rw [hfin, ringChar.eq R 2]) σ
  simpa [hfin] using hpow

end exteriorPower
