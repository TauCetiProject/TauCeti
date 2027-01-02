/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.FieldTheory.Minpoly.TorsionFree
import TauCeti.GroupTheory.OrderOfElement.InfiniteOrder
import TauCeti.LinearAlgebra.Eigenspace.Decomposition
import TauCeti.LinearAlgebra.Matrix.DetDescent
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Endomorphisms scaled by conjugation

Let `F` and `N` be endomorphisms of a module `M` over a commutative ring with
`F * N = c • (N * F)`. Then `N` maps the generalized `μ`-eigenspace of `F` into the generalized
`c μ`-eigenspace (`Module.End.mapsTo_maxGenEigenspace_of_mul_eq_smul_mul`).

If `V` is a vector space of finite dimension `n` over a field, `F` is injective and `c ^ k ≠ 1` for
`1 ≤ k ≤ n`, then `N ^ n = 0` (`Module.End.pow_finrank_eq_zero_of_mul_eq_smul_mul`): `N` and `c • N`
are conjugate, so scaling the roots of the minimal polynomial of `N` by `c` does not change it, and
all its coefficients below the leading one vanish.

If `V` is a finite-dimensional vector space over a field `K`, `F` is injective and `c` has
infinite multiplicative order, then for every `a ≠ 0` there is an automorphism `g` of `V` which
commutes with every endomorphism commuting with `F` and satisfies `g * N = a • (N * g)`, so that
`g` conjugates `N` to `a • N`, that is `g * N * g⁻¹ = a • N`, while fixing everything that
commutes with `F`
(`Module.End.exists_mul_eq_smul_mul_of_mul_eq_smul_mul`).

For `c = 0` the endomorphism `N` vanishes, and over a finite field every `c ≠ 0` has finite order,
so the content is the case of an infinite field and `c ≠ 0`. Over an algebraically closed field
the automorphism acts on the generalized `μ`-eigenspace of `F` by `a ^ k(μ)`, where `k : K → ℤ`
satisfies `k (c * μ) = k μ + 1` for `μ ≠ 0`: such an exponent exists because the powers of `c`
act freely on `Kˣ` (`TauCeti.exists_apply_mul_eq_add_one_of_not_isOfFinOrder`). The eigenvalue `0`
does not occur since `F` is injective (`Module.End.maxGenEigenspace_zero_eq_bot_of_injective`),
and the generalized eigenspaces decompose `V` (`Module.End.isInternal_maxGenEigenspace`), so the
automorphism is `Module.End.scalarOn F fun μ ↦ a ^ k μ`. Over an infinite field the automorphism
found over the algebraic closure descends, by the matrix form of the Noether–Deuring theorem
`Matrix.exists_det_ne_zero_forall_mul_eq_mul_of_algebraMap`.

This is the linear algebra behind the isomorphism `(r, N) ≅ (r, a N)` of Weil–Deligne parameters
with finite inertia image, `TauCeti.WeilDeligneParameter.nonempty_iso_rescale`: there `F` is the
image of a suitable power of a Frobenius element, which commutes with the whole Weil action, and
`c` is a nonzero power of `q`.

## Main results

* `Module.End.mapsTo_maxGenEigenspace_of_mul_eq_smul_mul`: `N` maps the generalized
  `μ`-eigenspace of `F` into the generalized `c μ`-eigenspace.
* `Module.End.pow_finrank_eq_zero_of_mul_eq_smul_mul`: `N` is nilpotent when no `c ^ k` with
  `1 ≤ k ≤ dim V` is `1`.
* `Module.End.exists_det_pow_sub_one_eq_zero_of_mul_eq_mul_mul`: if `F` and `N` are injective,
  `F * N = T * (N * F)` and `T` commutes with both, then `T ^ k - 1` is singular for some
  `1 ≤ k ≤ dim V`.
* `Module.End.exists_mul_eq_smul_mul_of_mul_eq_smul_mul`: the automorphism `g`.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), proof of §8.4.3, p. 569, for the
  results on `F * N = c • (N * F)`.
* H. Zassenhaus, *Beweis eines Satzes über diskrete Gruppen*, Abh. Math. Sem. Univ. Hamburg 12
  (1938), 289–312.
* M. S. Raghunathan, *Discrete Subgroups of Lie Groups*, Ergebnisse der Mathematik 68, Springer,
  1972, Chapter VIII.

The last two treat the theorem of Zassenhaus on discrete subgroups, the setting of
`Module.End.exists_det_pow_sub_one_eq_zero_of_mul_eq_mul_mul`.
-/

public section

namespace Module.End

open Function
open scoped TensorProduct

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If `F * N = c • (N * F)`, then `N` maps the generalized `μ`-eigenspace of `F` into the
generalized `c μ`-eigenspace. -/
theorem mapsTo_maxGenEigenspace_of_mul_eq_smul_mul {F N : End R M} {c : R}
    (h : F * N = c • (N * F)) (μ : R) :
    Set.MapsTo N (F.maxGenEigenspace μ) (F.maxGenEigenspace (c * μ)) := fun _ hv ↦
  mapsTo_genEigenspace_of_comp N (by rw [← mul_eq_comp, h, mul_eq_comp, LinearMap.comp_smul])
    (c * μ) ⊤ (genEigenspace_le_smul F μ c ⊤ hv)

end CommRing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Nilpotency of an endomorphism that conjugation scales.** Let `F` be an injective endomorphism
of a vector space of finite dimension `n` and `F * N = c • (N * F)`, where `c ^ k ≠ 1` for
`1 ≤ k ≤ n`. Then `N ^ n = 0`. -/
theorem pow_finrank_eq_zero_of_mul_eq_smul_mul [FiniteDimensional K V] {F N : End K V}
    (hF : Injective F) {c : K} (hFN : F * N = c • (N * F))
    (hc : ∀ k, 0 < k → k ≤ Module.finrank K V → c ^ k ≠ 1) : N ^ Module.finrank K V = 0 := by
  rcases eq_or_ne c 0 with rfl | hc0
  · -- `F * N = 0` and `F` is injective, so `N = 0`
    have hN : N = 0 := LinearMap.ext fun v ↦ hF <| by
      simpa using LinearMap.congr_fun hFN v
    rcases (Module.finrank K V).eq_zero_or_pos with h0 | h0
    · have := Module.finrank_zero_iff.mp h0
      exact Subsingleton.elim _ _
    · rw [hN, zero_pow h0.ne']
  let P := minpoly K N
  have hN : IsIntegral K N := Algebra.IsIntegral.isIntegral N
  have hP : P.Monic := minpoly.monic hN
  have hdeg : P.natDegree ≤ Module.finrank K V := by
    rw [← LinearMap.charpoly_natDegree N]
    exact Polynomial.natDegree_le_of_dvd (LinearMap.minpoly_dvd_charpoly N)
      (LinearMap.charpoly_monic N).ne_zero
  -- `c • N = F N F⁻¹` has the same minimal polynomial as `N`.
  have hconj : minpoly K (c • N) = P := by
    let e := LinearEquiv.ofInjectiveEndo F hF
    refine Eq.trans (congrArg (minpoly K) ?_) (minpoly.algEquiv_eq (e.conjAlgEquiv K) N)
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨w, rfl⟩ := e.surjective v
    rw [LinearEquiv.conjAlgEquiv_apply_apply, e.symm_apply_apply]
    simpa only [e, LinearEquiv.coe_ofInjectiveEndo, mul_apply_eq_comp, LinearMap.smul_apply]
      using (LinearMap.congr_fun hFN w).symm
  have hscale : P.scaleRoots c = P :=
    (TauCeti.minpoly.isIntegrallyClosed_smul_of_isTorsionFree hc0 hN).symm.trans hconj
  -- Comparing coefficients leaves only the leading term of `P`.
  have hX : P = Polynomial.X ^ P.natDegree := by
    refine (Polynomial.Monic.eq_X_pow_iff_natDegree_le_natTrailingDegree hP).mpr <|
      Polynomial.le_natTrailingDegree hP.ne_zero fun j hj ↦ ?_
    have h := congrArg (·.coeff j) hscale
    simp only [Polynomial.coeff_scaleRoots] at h
    by_contra h0
    exact hc (P.natDegree - j) (by omega) (by omega) (mul_right_injective₀ h0 (by simpa using h))
  have hzero : N ^ P.natDegree = 0 := by
    have h := minpoly.aeval K N
    rwa [show minpoly K N = Polynomial.X ^ P.natDegree from hX, Polynomial.aeval_X_pow] at h
  exact pow_eq_zero_of_le hdeg hzero

/-- The case of `exists_det_pow_sub_one_eq_zero_of_mul_eq_mul_mul` over an algebraically closed
field: `F` and `N` preserve the eigenspaces of `T`, and on one of them `T` is a scalar. -/
private theorem exists_det_pow_sub_one_eq_zero_of_isAlgClosed [IsAlgClosed K]
    [FiniteDimensional K V] [Nontrivial V] {F N T : End K V} (hF : Injective F) (hN : Injective N)
    (hTF : Commute T F) (hTN : Commute T N) (hFN : F * N = T * (N * F)) :
    ∃ k, 0 < k ∧ k ≤ Module.finrank K V ∧ LinearMap.det (T ^ k - 1) = 0 := by
  obtain ⟨μ, hμ⟩ := exists_eigenvalue T
  let W := T.eigenspace μ
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hμ
  have hFW : ∀ v ∈ W, F v ∈ W := fun v hv ↦ mapsTo_genEigenspace_of_comm hTF μ 1 hv
  have hNW : ∀ v ∈ W, N v ∈ W := fun v hv ↦ mapsTo_genEigenspace_of_comm hTN μ 1 hv
  let F' : End K W := F.restrict hFW
  let N' : End K W := N.restrict hNW
  have hF' : Injective F' := LinearMap.injective_restrict_iff hFW |>.2 <| by
    simp [LinearMap.ker_eq_bot.2 hF]
  have hN' : Injective N' := LinearMap.injective_restrict_iff hNW |>.2 <| by
    simp [LinearMap.ker_eq_bot.2 hN]
  have hFN' : F' * N' = μ • (N' * F') := LinearMap.ext fun v ↦ Subtype.ext <|
    (LinearMap.congr_fun hFN v).trans (mem_eigenspace_iff.1 (hNW _ (hFW v v.property)))
  -- some power `μ ^ k` is `1`, for otherwise `N` would be nilpotent on `W`
  obtain ⟨k, hk, hkW, hμk⟩ : ∃ k, 0 < k ∧ k ≤ Module.finrank K W ∧ μ ^ k = 1 := by
    by_contra! h
    have hpow : Injective (N' ^ Module.finrank K W) := by
      rw [FunLike.coe_pow_eq_iterate]
      exact hN'.iterate _
    rw [pow_finrank_eq_zero_of_mul_eq_smul_mul hF' hFN' h] at hpow
    obtain ⟨v, hv⟩ := exists_ne (0 : W)
    exact hv (hpow (by simp))
  refine ⟨k, hk, hkW.trans (Submodule.finrank_le W), LinearMap.det_eq_zero_iff_ker_ne_bot.2 ?_⟩
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  exact (Submodule.ne_bot_iff _).2 ⟨v, by simp [hv.pow_apply, hμk], hv.2⟩

/-- **A commutator of automorphisms that commutes with them has a power with eigenvalue `1`.**
Let `F` and `N` be injective endomorphisms of a nonzero finite-dimensional vector space `V` and
`F * N = T * (N * F)`, where `T` commutes with `F` and with `N`. Then `T ^ k - 1` is singular for
some `1 ≤ k ≤ dim V`. -/
theorem exists_det_pow_sub_one_eq_zero_of_mul_eq_mul_mul [FiniteDimensional K V] [Nontrivial V]
    {F N T : End K V} (hF : Injective F) (hN : Injective N) (hTF : Commute T F)
    (hTN : Commute T N) (hFN : F * N = T * (N * F)) :
    ∃ k, 0 < k ∧ k ≤ Module.finrank K V ∧ LinearMap.det (T ^ k - 1) = 0 := by
  let ψ := Module.End.baseChangeHom K (AlgebraicClosure K) V
  have hinj {f : End K V} (hf : Injective f) : Injective (ψ f) :=
    (LinearMap.baseChange_injective_iff K V).2 hf
  have : FiniteDimensional (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] V) :=
    Module.Finite.base_change K (AlgebraicClosure K) V
  obtain ⟨k, hk, hkV, h⟩ := exists_det_pow_sub_one_eq_zero_of_isAlgClosed (hinj hF) (hinj hN)
    (hTF.map ψ) (hTN.map ψ) (by simpa only [map_mul] using congrArg ψ hFN)
  refine ⟨k, hk, by simpa using hkV, ?_⟩
  rw [← map_pow, ← map_one ψ, ← map_sub ψ] at h
  exact (algebraMap K (AlgebraicClosure K)).injective
    ((LinearMap.det_baseChange (A := AlgebraicClosure K) (T ^ k - 1)).symm.trans
      (h.trans (map_zero _).symm))

section IsAlgClosed

variable [IsAlgClosed K] [FiniteDimensional K V]

/-- The automorphism of `Module.End.exists_mul_eq_smul_mul_of_mul_eq_smul_mul` over an
algebraically closed field, for `c ≠ 0`: it acts on the generalized `μ`-eigenspace of `F` by
`a ^ k(μ)`. -/
private theorem exists_mul_eq_smul_mul_of_isAlgClosed {F N : End K V} (hF : Injective F) {c : K}
    (hc0 : c ≠ 0) (hc : ¬IsOfFinOrder c) (hFN : F * N = c • (N * F)) {a : K} (ha : a ≠ 0) :
    ∃ g : (End K V)ˣ, (∀ T : End K V, Commute F T → Commute (g : End K V) T) ∧
      (g : End K V) * N = a • (N * g) := by
  classical
  obtain ⟨e, he⟩ := TauCeti.exists_apply_mul_eq_add_one_of_not_isOfFinOrder
    (u := Units.mk0 c hc0) (Units.isOfFinOrder_val.not.mp hc)
  let k : K → ℤ := fun μ ↦ if h : μ = 0 then 0 else e (Units.mk0 μ h)
  have hspan := iSup_maxGenEigenspace_eq_top F
  have hk (μ : K) (hμ : μ ≠ 0) : k (c * μ) = k μ + 1 := by
    have hu : Units.mk0 (c * μ) (mul_ne_zero hc0 hμ) = Units.mk0 μ hμ * Units.mk0 c hc0 :=
      Units.ext (mul_comm c μ)
    simp only [k, hμ, mul_ne_zero hc0 hμ, dite_false, hu, he]
  have hunit (m₁ m₂ : K → ℤ) (h : ∀ μ, m₁ μ + m₂ μ = 0) :
      scalarOn F (fun μ ↦ a ^ m₁ μ) * scalarOn F (fun μ ↦ a ^ m₂ μ) = 1 := by
    rw [← scalarOn_mul, ← scalarOn_one hspan]
    congr 1
    funext μ
    rw [Pi.mul_apply, Pi.one_apply, ← zpow_add₀ ha, h, zpow_zero]
  refine ⟨⟨scalarOn F fun μ ↦ a ^ k μ, scalarOn F fun μ ↦ a ^ (-k μ),
    hunit _ _ fun μ ↦ add_neg_cancel _, hunit _ _ fun μ ↦ neg_add_cancel _⟩,
    fun T hT ↦ commute_scalarOn hT _, ?_⟩
  refine Submodule.hom_ext_of_iSup_eq_top hspan fun μ v hv ↦ ?_
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [maxGenEigenspace_zero_eq_bot_of_injective hF, Submodule.mem_bot] at hv
    simp [hv]
  · have hNv := mapsTo_maxGenEigenspace_of_mul_eq_smul_mul hFN μ hv
    rw [mul_apply_eq_comp, scalarOn_apply hspan _ hNv, LinearMap.smul_apply,
      mul_apply_eq_comp, scalarOn_apply hspan _ hv, map_smul, smul_smul, hk μ hμ,
      zpow_add_one₀ ha, mul_comm]

end IsAlgClosed

/-- The matrix step of the descent: a nonsingular matrix `Y` commuting with the matrices of the
endomorphisms commuting with `F`, with `(a • N) * Y = Y * N` in matrices, is the matrix of an
automorphism `g` with the same properties. -/
private theorem exists_unit_of_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K V)
    {F N : End K V} {a : K} {Y : Matrix ι ι K} (hY : Y.det ≠ 0)
    (hT : ∀ T : End K V, Commute F T →
      LinearMap.toMatrixAlgEquiv b T * Y = Y * LinearMap.toMatrixAlgEquiv b T)
    (hN : (a • LinearMap.toMatrixAlgEquiv b N) * Y = Y * LinearMap.toMatrixAlgEquiv b N) :
    ∃ g : (End K V)ˣ, (∀ T : End K V, Commute F T → Commute (g : End K V) T) ∧
      (g : End K V) * N = a • (N * g) := by
  let M := LinearMap.toMatrixAlgEquiv b
  have hYu : IsUnit Y := (Matrix.isUnit_iff_isUnit_det Y).mpr (isUnit_iff_ne_zero.mpr hY)
  have hgu : IsUnit (M.symm Y) := hYu.map M.symm
  refine ⟨hgu.unit, fun T hT' ↦ ?_, ?_⟩
  · refine (commute_iff_eq _ _).mpr ?_
    rw [IsUnit.unit_spec]
    apply M.injective
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
    exact (hT T hT').symm
  · rw [IsUnit.unit_spec]
    apply M.injective
    rw [map_mul, map_smul, map_mul, AlgEquiv.apply_symm_apply, ← Matrix.smul_mul]
    exact hN.symm

/-- The automorphism of `Module.End.exists_mul_eq_smul_mul_of_mul_eq_smul_mul` over an infinite
field, for `c ≠ 0`: constructed over the algebraic closure, it descends by the Noether–Deuring
theorem for infinite fields. -/
private theorem exists_mul_eq_smul_mul_of_infinite [Infinite K] [FiniteDimensional K V]
    {F N : End K V} (hF : Injective F) {c : K} (hc0 : c ≠ 0) (hc : ¬IsOfFinOrder c)
    (hFN : F * N = c • (N * F)) {a : K} (ha : a ≠ 0) :
    ∃ g : (End K V)ˣ, (∀ T : End K V, Commute F T → Commute (g : End K V) T) ∧
      (g : End K V) * N = a • (N * g) := by
  classical
  let L := AlgebraicClosure K
  let b := Module.finBasis K V
  let n := Module.finrank K V
  let M : End K V ≃ₐ[K] Matrix (Fin n) (Fin n) K := LinearMap.toMatrixAlgEquiv b
  -- `P` identifies endomorphisms of `Fin n → L` with matrices; `ψ` is base change to `L`
  let P := LinearMap.toMatrixAlgEquiv' (R := L) (n := Fin n)
  let ψ : End K V →ₐ[K] End L (Fin n → L) :=
    (P.symm.restrictScalars K).toAlgHom.comp ((Algebra.ofId K L).mapMatrix.comp M.toAlgHom)
  have hψ (T : End K V) : P (ψ T) = (M T).map (algebraMap K L) := by
    ext i j
    simp [ψ, AlgHom.mapMatrix_apply]
  have hψsmul (x : K) (T : End K V) : ψ (x • T) = algebraMap K L x • ψ T := by
    rw [map_smul, algebraMap_smul]
  have hFu : IsUnit F :=
    (Module.End.isUnit_iff F).mpr ⟨hF, LinearMap.injective_iff_surjective.mp hF⟩
  have hFL : Injective (ψ F) := ((Module.End.isUnit_iff _).mp (hFu.map ψ)).injective
  have hcL : ¬IsOfFinOrder (algebraMap K L c) :=
    ((algebraMap K L).injective.isOfFinOrder_iff (f := (algebraMap K L : K →* L))).not.mpr hc
  have hFNL : ψ F * ψ N = algebraMap K L c • (ψ N * ψ F) := by
    rw [← map_mul, ← map_mul, ← hψsmul, hFN]
  obtain ⟨gL, hgT, hgN⟩ := exists_mul_eq_smul_mul_of_isAlgClosed hFL
    ((map_ne_zero _).mpr hc0) hcL hFNL ((map_ne_zero (algebraMap K L)).mpr ha)
  let X : Matrix (Fin n) (Fin n) L := P gL
  have hX : X.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det X).mp (gL.isUnit.map P)).ne_zero
  -- the relations satisfied by `gL` translate into relations between matrices
  have hmat (T : End K V) {x : L} (h : (gL : End L (Fin n → L)) * ψ T = x • (ψ T * gL)) :
      x • ((M T).map (algebraMap K L) * X) = X * (M T).map (algebraMap K L) := by
    simpa only [map_mul, map_smul, hψ] using (congrArg P h).symm
  let ι := Option {T : End K V // Commute F T}
  let A : ι → Matrix (Fin n) (Fin n) K := fun s ↦ s.elim (M N) fun T ↦ M T
  let B : ι → Matrix (Fin n) (Fin n) K := fun s ↦ s.elim (a • M N) fun T ↦ M T
  obtain ⟨Y, hY, hYAB⟩ := Matrix.exists_det_ne_zero_forall_mul_eq_mul_of_algebraMap A B hX
    (by
      rintro (_ | ⟨T, hT⟩)
      · simpa only [B, A, Option.elim_none, Matrix.map_smul' _ a _ (map_mul _), Matrix.smul_mul]
          using hmat N hgN
      · simpa only [A, B, Option.elim_some, one_smul] using
          hmat T (x := 1) (by rw [one_smul]; exact (hgT _ (hT.map ψ)).eq))
  exact exists_unit_of_matrix b hY (fun T hT ↦ hYAB (some ⟨T, hT⟩)) (hYAB none)

/-- **Rescaling a conjugation-scaled endomorphism.** Let `F` be an injective endomorphism of a
finite-dimensional vector space and `F * N = c • (N * F)` with `c` of infinite multiplicative
order. For every `a ≠ 0` there is an automorphism `g` commuting with every endomorphism that
commutes with `F`, with `g * N = a • (N * g)`. -/
theorem exists_mul_eq_smul_mul_of_mul_eq_smul_mul [FiniteDimensional K V] {F N : End K V}
    (hF : Injective F) {c : K} (hc : ¬IsOfFinOrder c) (hFN : F * N = c • (N * F)) {a : K}
    (ha : a ≠ 0) :
    ∃ g : (End K V)ˣ, (∀ T : End K V, Commute F T → Commute (g : End K V) T) ∧
      (g : End K V) * N = a • (N * g) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · -- `F * N = 0` and `F` is injective, so `N = 0`
    have hN : N = 0 := LinearMap.ext fun v ↦ hF <| by
      simpa using LinearMap.congr_fun hFN v
    exact ⟨1, fun T _ ↦ Commute.one_left T, by simp [hN]⟩
  cases finite_or_infinite K with
  | inl _ =>
    -- over a finite field every nonzero element has finite order
    exact absurd (Units.isOfFinOrder_val.mpr (isOfFinOrder_of_finite (Units.mk0 c hc0))) hc
  | inr _ => exact exists_mul_eq_smul_mul_of_infinite hF hc0 hc hFN ha

end Module.End
