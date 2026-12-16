/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.LinearAlgebra.ExteriorPower.AlternatingMatrix
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Determinant
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.Matrix.Pfaffian.DividedPower

/-!
# Pfaffian of an exterior two-form

For a finite free module `M` over a commutative ring `R`, `ω : ⋀[R]^2 M` induces an alternating
bilinear form `exteriorPower.toDualBilin ω` on `Module.Dual R M`, coordinate matrices
`b.toAlternatingMatrix ω` with Pfaffian `b.pfaffian ω`, and the basis-independent top form
`exteriorPower.pfaffian ω : ⋀[R]^(Module.finrank R M) M`. Over a domain, the Pfaffian is
nonzero exactly when the induced form is nondegenerate. In even rank `r`, the `(r/2)`-fold
wedge product is `(r/2)!` times the Pfaffian. It can therefore vanish in positive characteristic
even for a nondegenerate form.
-/

public section

open scoped Matrix TensorProduct

namespace Module.Basis

variable {R M N ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The Pfaffian of an exterior two-form `ω : ⋀[R]^2 M` relative to a finite linearly ordered
basis `b`. -/
noncomputable def pfaffian [LinearOrder ι] [Fintype ι] (b : Module.Basis ι R M)
    (ω : ⋀[R]^2 M) : R :=
  (b.toAlternatingMatrix ω).pfaffian

/-- The basis Pfaffian is the Pfaffian of the alternating coordinate matrix. -/
theorem pfaffian_def [LinearOrder ι] [Fintype ι] (b : Module.Basis ι R M) (ω : ⋀[R]^2 M) :
    b.pfaffian ω = (b.toAlternatingMatrix ω).pfaffian := by rw [pfaffian]

/-- Scaling behavior of `b.pfaffian`. -/
theorem pfaffian_smul [LinearOrder ι] [Fintype ι] (b : Module.Basis ι R M) (c : R)
    (ω : ⋀[R]^2 M) : b.pfaffian (c • ω) = c ^ (Fintype.card ι / 2) * b.pfaffian ω := by
  simp [pfaffian, Matrix.pfaffian_smul]

/-- Functoriality of `Module.Basis.pfaffian` under a linear map `f : M →ₗ[R] N`. -/
theorem pfaffian_map [LinearOrder ι] [Fintype ι]
    (b : Module.Basis ι R M) (c : Module.Basis ι R N) (f : M →ₗ[R] N) (ω : ⋀[R]^2 M) :
    c.pfaffian (exteriorPower.map 2 f ω) = (LinearMap.toMatrix b c f).det * b.pfaffian ω := by
  have hmatrix : c.toMatrix (f ∘ b) = LinearMap.toMatrix b c f := by
    ext i j
    simp [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
  rw [pfaffian_def, toAlternatingMatrix_map b c f ω, hmatrix, pfaffian_def]
  exact Matrix.pfaffian_mul_mul_transpose _ _ (b.toAlternatingMatrix_transpose ω)
    (b.toAlternatingMatrix_diag ω)

/-- The basis Pfaffian is preserved by an order-preserving reindexing. -/
theorem pfaffian_reindex_orderIso [LinearOrder ι] [Fintype ι] [LinearOrder κ] [Fintype κ]
    (b : Module.Basis ι R M) (e : κ ≃o ι) (ω : ⋀[R]^2 M) :
    (b.reindex e.symm.toEquiv).pfaffian ω = b.pfaffian ω := by
  have hcoord (i : κ) :
      (b.reindex e.symm.toEquiv).coord i = b.coord (e i) := by
    ext x
    simp
  have hm : (b.reindex e.symm.toEquiv).toAlternatingMatrix ω =
      (b.toAlternatingMatrix ω).submatrix e e := by
    ext i j
    simp only [toAlternatingMatrix_apply, Matrix.submatrix_apply, hcoord]
  rw [pfaffian, hm, Matrix.pfaffian_submatrix_orderIso, pfaffian]

/-- Independence of `b.pfaffian ω • b.topVector` on the choice of basis `b`. -/
theorem pfaffian_smul_topVector_eq [Nontrivial R] [LinearOrder ι] [Fintype ι]
    [LinearOrder κ] [Fintype κ] (b : Module.Basis ι R M) (c : Module.Basis κ R M)
    (ω : ⋀[R]^2 M) : b.pfaffian ω • b.topVector = c.pfaffian ω • c.topVector := by
  classical
  let eb := Fintype.orderIsoFinOfCardEq ι (Module.finrank_eq_card_basis b).symm
  let ec := Fintype.orderIsoFinOfCardEq κ (Module.finrank_eq_card_basis c).symm
  let b' := b.reindex eb.symm.toEquiv
  let c' := c.reindex ec.symm.toEquiv
  have hpf := pfaffian_map b' c' LinearMap.id ω
  rw [exteriorPower.map_id, LinearMap.id_apply] at hpf
  have htop : b.topVector = (LinearMap.toMatrix b' c' LinearMap.id).det • c.topVector := by
    rw [b.topVector_eq_ιMulti_orderIso eb, c.topVector_eq_ιMulti_orderIso ec]
    have hcoe : (⇑b ∘ ⇑eb) = ⇑b' := funext fun j ↦ by simp [b']
    have hcoe2 : (⇑c ∘ ⇑ec) = ⇑c' := funext fun i ↦ by simp [c']
    rw [hcoe, hcoe2, c'.exteriorPower_ιMulti_eq_det_smul, Module.Basis.det_apply,
      LinearMap.toMatrix_id_eq_basis_toMatrix]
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
    [Module.Finite R M] {ι : Type*} [LinearOrder ι] [Fintype ι]
    (b : Module.Basis ι R M) (ω : ⋀[R]^2 M) :
    b.exteriorPowerFinrankEquiv (pfaffian ω) = b.pfaffian ω := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [pfaffian_eq_basis b ω, map_smul, b.exteriorPowerFinrankEquiv_apply_topVector,
      smul_eq_mul, mul_one]

/-- The Pfaffian of an exterior two-form vanishes in odd rank. -/
theorem pfaffian_eq_zero_of_odd_finrank [Module.Free R M] [Module.Finite R M]
    (h : Odd (Module.finrank R M)) (ω : ⋀[R]^2 M) : pfaffian ω = 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact @Subsingleton.elim _ (Module.subsingleton R _) _ _
  · let b := Module.finBasis R M
    rw [pfaffian_eq_basis b ω, Module.Basis.pfaffian_def,
      Matrix.pfaffian_eq_zero_of_odd_card _ (by simpa using h), zero_smul]

/-- Scaling behavior of `exteriorPower.pfaffian`. -/
theorem pfaffian_smul [Module.Free R M] [Module.Finite R M] (c : R) (ω : ⋀[R]^2 M) :
    pfaffian (c • ω) = c ^ (Module.finrank R M / 2) • pfaffian ω := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact @Subsingleton.elim _ (Module.subsingleton R _) _ _
  · let b := Module.finBasis R M
    rw [pfaffian_eq_basis b (c • ω), pfaffian_eq_basis b ω, b.pfaffian_smul,
      Fintype.card_fin, smul_smul]

/-- The Pfaffian is natural under linear maps between finite free modules of equal rank. -/
theorem pfaffian_map_eq_map_pfaffian {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Free R M] [Module.Finite R M] [Module.Free R N] [Module.Finite R N]
    (f : M →ₗ[R] N) (h : Module.finrank R M = Module.finrank R N) (ω : ⋀[R]^2 M) :
    LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· N) h.symm) (pfaffian (map 2 f ω)) =
      map (Module.finrank R M) f (pfaffian ω) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact @Subsingleton.elim _ (Module.subsingleton R _) _ _
  · let b := Module.finBasis R M
    let c := Module.finBasisOfFinrankEq R N h.symm
    rw [pfaffian_eq_basis c _, pfaffian_eq_basis b ω, b.pfaffian_map c f, map_smul,
      map_smul, mul_comm ((LinearMap.toMatrix b c f).det), mul_smul]
    apply congrArg (b.pfaffian ω • ·)
    have hb : b.topVector = ιMulti R (Module.finrank R M) b := by
      simpa using b.topVector_eq_ιMulti rfl
    have hdet : c.det (f ∘ b) = (LinearMap.toMatrix b c f).det := by
      rw [Module.Basis.det_apply, LinearMap.toMatrix_eq_basisToMatrix]
    apply Subtype.ext
    rw [Submodule.coe_smul, LinearEquiv.coe_ofEq_apply, hb, map_apply_ιMulti,
      c.exteriorPower_ιMulti_eq_det_smul, hdet, Submodule.coe_smul,
      c.coe_topVector_eq_ιMulti h.symm,
      ιMulti_apply_coe]

/-- Effect of an endomorphism `f` on `exteriorPower.pfaffian`. -/
theorem pfaffian_map [Module.Free R M] [Module.Finite R M] (f : M →ₗ[R] M) (ω : ⋀[R]^2 M) :
    pfaffian (map 2 f ω) = f.det • pfaffian ω := by
  simpa only [LinearEquiv.ofEq_rfl, LinearEquiv.refl_apply,
    LinearMap.map_exteriorPower_finrank_eq_det_smul, LinearMap.smul_apply, LinearMap.id_apply] using
    pfaffian_map_eq_map_pfaffian f rfl ω

/-- Base-change compatibility of `exteriorPower.pfaffian` along `R →+* A`. -/
theorem pfaffian_baseChange [Module.Free R M] [Module.Finite R M]
    (A : Type*) [CommRing A] [Algebra R A] (ω : ⋀[R]^2 M) :
    ExteriorAlgebra.baseChangeEquiv R M A (1 ⊗ₜ[R] (pfaffian ω : ExteriorAlgebra R M)) =
      (pfaffian (baseChangeEquiv R M A 2 (1 ⊗ₜ[R] ω)) : ExteriorAlgebra A (A ⊗[R] M)) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact @Subsingleton.elim _ (Module.subsingleton A _) _ _
  · have : Nontrivial R := RingHom.domain_nontrivial (algebraMap R A)
    let b := Module.finBasis R M
    let bA := b.baseChange A
    have hfin : Module.finrank A (A ⊗[R] M) = Module.finrank R M :=
      (Module.finrank_eq_card_basis bA).trans (Fintype.card_fin _)
    have hpf : bA.pfaffian (baseChangeEquiv R M A 2 (1 ⊗ₜ[R] ω)) =
        algebraMap R A (b.pfaffian ω) := by
      rw [Module.Basis.pfaffian_def, b.toAlternatingMatrix_baseChange A ω, Matrix.pfaffian_map,
        Module.Basis.pfaffian_def]
    have htop : (bA.topVector : ExteriorAlgebra A (A ⊗[R] M)) =
        ExteriorAlgebra.baseChangeEquiv R M A (1 ⊗ₜ[R] (b.topVector : ExteriorAlgebra R M)) := by
      have h := TauCeti.exteriorPower.coe_baseChangeEquiv_tmul A (Module.finrank R M) 1
        (ιMulti R (Module.finrank R M) b)
      rw [baseChangeEquiv_tmul_ιMulti, one_smul, ιMulti_apply_coe, ιMulti_apply_coe] at h
      have hbA : (bA : Fin (Module.finrank R M) → A ⊗[R] M) = fun j ↦ 1 ⊗ₜ[R] b j :=
        funext (Module.Basis.baseChange_apply A b)
      rw [bA.coe_topVector_eq_ιMulti hfin, b.coe_topVector_eq_ιMulti rfl, hbA]
      exact h
    rw [pfaffian_eq_basis b ω, pfaffian_eq_basis bA _, Submodule.coe_smul, Submodule.coe_smul,
      TensorProduct.tmul_smul, ← algebraMap_smul A, map_smul, hpf, htop]

private theorem coe_eq_factorial_smul_pairDividedPower {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι R M) (ω : ⋀[R]^2 M) (k : ℕ) :
    (ω : ExteriorAlgebra R M) ^ k =
      k.factorial • TauCeti.pairDividedPower
        (fun i j ↦ ExteriorAlgebra.ι_add_mul_swap (R := R) (b i) (b j))
        (fun p ↦ b.toAlternatingMatrix ω p.1 p.2) {p | p.1 < p.2} k := by
  classical
  rw [TauCeti.factorial_smul_pairDividedPower _ (fun i ↦ ExteriorAlgebra.ι_sq_zero (R := R) (b i))]
  have hsum := congrArg Subtype.val (b.sum_toAlternatingMatrix_smul_ιMulti ω)
  simp only [Submodule.coe_sum, Submodule.coe_smul, coe_ιMulti_two] at hsum
  rw [hsum]

/-- In even rank `r`, the `(r/2)`-fold wedge product of `ω` with itself is `(r/2)! • pfaffian ω`
in the exterior algebra. -/
theorem pow_coe_eq_factorial_smul_pfaffian [Module.Free R M] [Module.Finite R M]
    (heven : Even (Module.finrank R M)) (ω : ⋀[R]^2 M) :
    (ω : ExteriorAlgebra R M) ^ (Module.finrank R M / 2) =
      (Module.finrank R M / 2).factorial • (pfaffian ω : ExteriorAlgebra R M) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact @Subsingleton.elim _ (Module.subsingleton R _) _ _
  · obtain ⟨k, hk⟩ := heven
    have hfin : Module.finrank R M = 2 * k := by omega
    have hhalf : Module.finrank R M / 2 = k := by omega
    rw [hhalf]
    let b := Module.finBasisOfFinrankEq R M hfin
    rw [coe_eq_factorial_smul_pairDividedPower b ω,
      TauCeti.pairDividedPower_eq_pfaffian_smul_prod_ofFn _
        (fun i ↦ ExteriorAlgebra.ι_sq_zero (R := R) (b i)),
      pfaffian_eq_basis b ω, Submodule.coe_smul, b.coe_topVector_eq_ιMulti hfin,
      ExteriorAlgebra.ιMulti_apply, Module.Basis.pfaffian_def]

/-- In rank two the canonical Pfaffian is the original bivector in the exterior algebra. -/
theorem pfaffian_eq_self_of_finrank_eq_two [Module.Free R M] [Module.Finite R M]
    (h : Module.finrank R M = 2) (ω : ⋀[R]^2 M) :
    (pfaffian ω : ExteriorAlgebra R M) = ω := by
  have heven : Even (Module.finrank R M) := by rw [h]; decide
  have hhalf : Module.finrank R M / 2 = 1 := by omega
  simpa [hhalf] using (pow_coe_eq_factorial_smul_pfaffian heven ω).symm

/-- The induced form is nondegenerate exactly when its Pfaffian coordinate is a non-zero-divisor. -/
theorem toDualBilin_nondegenerate_iff_isRegular_pfaffian
    {ι : Type*} [Fintype ι] [LinearOrder ι] (b : Module.Basis ι R M) (ω : ⋀[R]^2 M) :
    (toDualBilin ω).Nondegenerate ↔ IsRegular (b.pfaffian ω) := by
  classical
  rw [← LinearMap.BilinForm.nondegenerate_toMatrix_iff b.dualBasis,
    b.toMatrix_dualBasis_toDualBilin, Matrix.nondegenerate_iff_nonsingular,
    Matrix.nonsingular_iff_det_mem_nonZeroDivisors, ← isRegular_iff_mem_nonZeroDivisors,
    ← Matrix.pfaffian_sq _ (b.toAlternatingMatrix_transpose ω) (b.toAlternatingMatrix_diag ω),
    IsRegular.pow_iff two_pos, Module.Basis.pfaffian_def]

/-- Over a domain, `toDualBilin ω` is nondegenerate if and only if `pfaffian ω ≠ 0`. -/
theorem toDualBilin_nondegenerate_iff_pfaffian_ne_zero [IsDomain R] [Module.Free R M]
    [Module.Finite R M] (ω : ⋀[R]^2 M) : (toDualBilin ω).Nondegenerate ↔ pfaffian ω ≠ 0 := by
  let b := Module.finBasis R M
  rw [toDualBilin_nondegenerate_iff_isRegular_pfaffian b, isRegular_iff_ne_zero,
    ← b.exteriorPowerFinrankEquiv_pfaffian ω]
  exact b.exteriorPowerFinrankEquiv.map_ne_zero_iff

/-- In even rank `r`, if `(r/2)!` is a non-zero-divisor, the `(r/2)`-fold wedge power
is nonzero exactly when the Pfaffian is nonzero. -/
theorem pow_coe_ne_zero_iff [Module.Free R M] [Module.Finite R M]
    (heven : Even (Module.finrank R M))
    (hfac : IsRegular ((Module.finrank R M / 2).factorial : R)) (ω : ⋀[R]^2 M) :
    (ω : ExteriorAlgebra R M) ^ (Module.finrank R M / 2) ≠ 0 ↔ pfaffian ω ≠ 0 := by
  rw [pow_coe_eq_factorial_smul_pfaffian heven ω, ← Nat.cast_smul_eq_nsmul R,
    ← Submodule.coe_smul, ne_eq, ne_eq, Submodule.coe_eq_zero]
  exact hfac.smul_ne_zero_iff_right

/-- For even rank `r` over a domain with `(r/2)! ≠ 0`, `ω ^ (r/2) ≠ 0` characterizes
nondegeneracy of `ω`. -/
theorem pow_coe_ne_zero_iff_nondegenerate [IsDomain R] [Module.Free R M] [Module.Finite R M]
    (heven : Even (Module.finrank R M))
    (hfac : ((Module.finrank R M / 2).factorial : R) ≠ 0) (ω : ⋀[R]^2 M) :
    (ω : ExteriorAlgebra R M) ^ (Module.finrank R M / 2) ≠ 0 ↔ (toDualBilin ω).Nondegenerate :=
  (pow_coe_ne_zero_iff heven (IsRegular.of_ne_zero hfac) ω).trans
    (toDualBilin_nondegenerate_iff_pfaffian_ne_zero ω).symm

/-- In positive characteristic, any wedge power of a bivector with exponent at least
the characteristic vanishes. -/
theorem pow_coe_eq_zero_of_ringChar_le [Module.Free R M] [Module.Finite R M]
    {k : ℕ} (hpos : 0 < ringChar R) (hle : ringChar R ≤ k) (ω : ⋀[R]^2 M) :
    (ω : ExteriorAlgebra R M) ^ k = 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact @Subsingleton.elim _ (Module.subsingleton R _) _ _
  · rw [coe_eq_factorial_smul_pairDividedPower (Module.finBasis R M) ω k,
      ← Nat.cast_smul_eq_nsmul R, (ringChar.spec R _).mpr (Nat.dvd_factorial hpos hle), zero_smul]

/-- Over a nontrivial ring of characteristic two there exists a rank-four bivector whose induced
dual form is nondegenerate, whose Pfaffian is nonzero, and whose square vanishes. -/
theorem exists_nondegenerate_pfaffian_ne_zero_and_pow_two_eq_zero [Nontrivial R] [CharP R 2] :
    ∃ σ : ⋀[R]^2 (Fin 4 → R), (toDualBilin σ).Nondegenerate ∧ pfaffian σ ≠ 0 ∧
      (σ : ExteriorAlgebra R (Fin 4 → R)) ^ 2 = 0 := by
  let b := Pi.basisFun R (Fin 4)
  let σ : ⋀[R]^2 (Fin 4 → R) := ιMulti R 2 ![b 0, b 1] + ιMulti R 2 ![b 2, b 3]
  have hb : b.pfaffian σ = 1 := by
    rw [Module.Basis.pfaffian_def, Matrix.pfaffian_fin_four]
    simp [σ, Module.Basis.coord_apply, b]
  have hnz : pfaffian σ ≠ 0 := by
    intro h
    have h1 : b.pfaffian σ = 0 := by simpa [h] using (b.exteriorPowerFinrankEquiv_pfaffian σ).symm
    exact one_ne_zero (hb.symm.trans h1)
  refine ⟨σ, (toDualBilin_nondegenerate_iff_isRegular_pfaffian b σ).mpr ?_, hnz, ?_⟩
  · rw [hb]
    exact isRegular_one
  · exact pow_coe_eq_zero_of_ringChar_le (by rw [ringChar.eq R 2]; decide)
      (by rw [ringChar.eq R 2]) σ

end exteriorPower
