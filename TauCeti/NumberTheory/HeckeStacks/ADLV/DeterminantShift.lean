/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Framing
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Superbasic
import TauCeti.RingTheory.Valuation.Integers

/-!
# The determinant components of the superbasic locus

Let `K` be a field with an additive valuation `v : K → ℤ ∪ {∞}`, valuation ring `O` and an element
`ϖ` of valuation `1`, and let `σ` be an automorphism of `K` preserving `v` and fixing `ϖ`, such as
the Frobenius of `W(k)[1/p]` or of `k((t))` for a perfect field `k`. Write
`b_n = TauCeti.ADLV.superbasicElement n ϖ` for the superbasic element of `GL_h(K)` of slope `n / h`,
`b_n e_i = e_{i+n}` where `e_{i+h} = ϖ e_i`.

The elements `b_n` form a commuting family, `b_{m+n} = b_m b_n`
(`TauCeti.ADLV.superbasicElement_add`), and are fixed by `σ` (`TauCeti.ADLV.map_superbasicElement`).
Hence every `b_n` lies in the `σ`-centralizer `J_b` of `b = b_m` and acts on the affine
Deligne–Lusztig locus of `b` by left multiplication. It moves a point `g GL_h(O)` from the
determinant component `v(det g) = d` to the component `d + n`. On the lattice `M = g O^h` it acts
as the `K`-linear map `b_n`, which translates the leading indices `A(M)` by `n` and Viehmann's
function `φ_M` by `n` in its argument ([Vie06, §2]; [Zhu17, end of the proof of Proposition 3.3]).

So every point of the locus of `b` and `ϖ^μ`, in any determinant component `d`, carries a unique
extended semi-module for `μ`, namely `(A(M) - d, φ_M(· + d))`
(`TauCeti.ADLV.existsUnique_extendedSemiModule_of_mem_of_valuation_det_eq`). For `d = 0` this is
`TauCeti.ADLV.existsUnique_extendedSemiModule_of_mem`, and the shift by `b_n` carries the label of
a point to the label of its image. By `TauCeti.finite_extendedSemiModule`, for `m` coprime to `h`
only finitely many labels occur on each determinant component.

## Main results

* `TauCeti.ADLV.superbasicElement_mem_stabilizer`: `b_n` lies in the `σ`-centralizer of `b_m`.
* `TauCeti.ADLV.valuation_det_superbasicElement_mul`: `v(det(b_n g)) = n v(ϖ) + v(det g)`; so
  `TauCeti.ADLV.superbasicElement_smul_affineDeligneLusztigPoints_inter`: `b_n` maps the points of
  the locus in the determinant component `d` onto those in the component `d + n`.
* `TauCeti.ADLV.leadingIndices_coefficientLattice_superbasicElement_mul` and
  `TauCeti.ADLV.frobeniusDivisibility_coefficientLattice_superbasicElement_mul`:
  `A(b_n M) = n + A(M)` and `φ_{b_n M}(a + n) = φ_M(a)`.
* `TauCeti.ADLV.existsUnique_extendedSemiModule_of_mem_of_valuation_det_eq`: the extended
  semi-module of a point of the locus in the determinant component `d`;
  `TauCeti.ADLV.existsUnique_extendedSemiModule_superbasicPhi` is the same statement for lattices
  over any ring of integers of `v`, such as `W(k)`.

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, §2.
* [Zhu17] X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*,
  Ann. of Math. 185 (2017), 403–492, §3.1.
-/

public section

namespace TauCeti.ADLV

open Matrix
open scoped MatrixGroups Pointwise

variable {K : Type*} [Field K] {h : ℕ} [NeZero h]

/-! ### The superbasic shift -/

/-- If `σ` fixes `ϖ`, every superbasic element `b_n` lies in the `σ`-centralizer of `b_m`, the
stabilizer of `b_m` under `σ`-twisted conjugation. -/
theorem superbasicElement_mem_stabilizer {σ : K →+* K} {ϖ : Kˣ} (hfix : σ ϖ = ϖ) (m n : ℕ) :
    superbasicElement (h := h) n ϖ ∈ @MulAction.stabilizer _ _ _
      (GeneralLinearGroup.map σ).twistedConjAction (superbasicElement m ϖ) := by
  have hu : Units.map (σ : K →* K) ϖ = ϖ := Units.ext hfix
  rw [MonoidHom.mem_stabilizer_twistedConjAction_iff, map_superbasicElement, hu,
    superbasicElement_mul_comm, mul_inv_cancel_right]

/-! ### The determinant -/

/-- **The determinant of the shift.** Left multiplication by `b_n` adds `n v(ϖ)` to the valuation
of the determinant. So if `v(ϖ) = 1`, the action of `b_n` on the affine Grassmannian moves the
determinant component `v(det g) = d` to the component `d + n`. -/
theorem valuation_det_superbasicElement_mul (v : AddValuation K (WithTop ℤ)) (n : ℕ) (ϖ : Kˣ)
    (g : GL (Fin h) K) :
    v (superbasicElement n ϖ * g : GL (Fin h) K).val.det = n • v ϖ + v g.val.det := by
  rw [Units.val_mul, Matrix.det_mul, v.map_mul]
  congr 1
  have hdet := congrArg (fun A : GL (Fin h) K => v A.val.det)
    ((superbasicElement_pow n h ϖ).trans (superbasicElement_mul_eq_scalar n ϖ))
  simp only [Units.val_pow_eq_pow_val, Matrix.det_pow, GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, v.map_pow, ← pow_mul] at hdet
  -- `h • v(det b_n) = (n * h) • v(ϖ)`, and both valuations are finite.
  have hu : ((superbasicElement n ϖ : GL (Fin h) K) : Matrix (Fin h) (Fin h) K).det ≠ 0 :=
    ((superbasicElement n ϖ).isUnit.map Matrix.detMonoidHom).ne_zero
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hu)
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr ϖ.ne_zero)
  rw [← ha, ← hc] at hdet ⊢
  norm_cast at hdet ⊢
  simp only [nsmul_eq_mul, Nat.cast_mul] at hdet ⊢
  have hh : (h : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne h
  exact mul_left_cancel₀ hh (by rw [hdet]; ring)

/-- **The shift identifies determinant components.** If `σ` fixes `ϖ`, left multiplication by
`b_n` maps the points of the affine Deligne–Lusztig locus of `b_m` (for any level `I` and any `w`)
whose representatives have `v(det g) = c` onto the points whose representatives have
`v(det g) = n v(ϖ) + c`. -/
theorem superbasicElement_smul_affineDeligneLusztigPoints_inter (v : AddValuation K (WithTop ℤ))
    {σ : K →+* K} {ϖ : Kˣ} (hfix : σ ϖ = ϖ) (I : Subgroup (GL (Fin h) K)) (m n : ℕ)
    (w : GL (Fin h) K) (c : WithTop ℤ) :
    superbasicElement (h := h) n ϖ • (affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I
        (superbasicElement m ϖ) w ∩
        {q | ∃ g : GL (Fin h) K, (g : GL (Fin h) K ⧸ I) = q ∧ v g.val.det = c}) =
      affineDeligneLusztigPoints (GeneralLinearGroup.map σ) I (superbasicElement m ϖ) w ∩
        {q | ∃ g : GL (Fin h) K, (g : GL (Fin h) K ⧸ I) = q ∧ v g.val.det = n • v ϖ + c} := by
  ext q
  rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_inter_iff, Set.mem_inter_iff,
    smul_mem_affineDeligneLusztigPoints_iff_of_mem_stabilizer
      (Subgroup.inv_mem _ (superbasicElement_mem_stabilizer hfix m n))]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨g, hg, hc⟩
    refine ⟨superbasicElement n ϖ * g, ?_, by rw [valuation_det_superbasicElement_mul, hc]⟩
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, hg, smul_inv_smul]
  · rintro ⟨g, hg, hc⟩
    refine ⟨(superbasicElement n ϖ)⁻¹ * g, ?_, ?_⟩
    · rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, hg]
    · rw [← mul_inv_cancel_left (superbasicElement n ϖ) g, valuation_det_superbasicElement_mul]
        at hc
      refine (WithTop.add_left_inj ?_).mp hc
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr ϖ.ne_zero)
      rw [← ha, ← WithTop.coe_nsmul]
      exact WithTop.coe_ne_top

/-! ### Leading indices and the Frobenius divisibility of the shifted lattice -/

variable {v : AddValuation K (WithTop ℤ)} {ϖ : Kˣ}

/-- The leading indices of the lattice `b_n g O^h` are those of `g O^h` translated by `n`. -/
theorem leadingIndices_coefficientLattice_superbasicElement_mul (hϖ : v ϖ = 1) (n : ℕ)
    (g : GL (Fin h) K) :
    leadingIndices v ((GeneralLinearGroup.coefficientLattice (superbasicElement n ϖ * g) :
        Submodule (AddValuation.toValuation v).integer (Fin h → K)) : Set (Fin h → K)) =
      (n : ℤ) +ᵥ leadingIndices v ((GeneralLinearGroup.coefficientLattice g :
        Submodule (AddValuation.toValuation v).integer (Fin h → K)) : Set (Fin h → K)) := by
  rw [GeneralLinearGroup.coefficientLattice_mul_left, Submodule.map_coe,
    LinearMap.coe_restrictScalars, mulVecLin_superbasicElement,
    leadingIndices_image_superbasicFrobenius (fun _ => rfl) hϖ]

/-- If `σ` fixes `ϖ`, Viehmann's function of the lattice `b_n g O^h` is that of `g O^h`
translated by `n`: `φ_{b_n M}(a + n) = φ_M(a)`. -/
theorem frobeniusDivisibility_coefficientLattice_superbasicElement_mul {m : ℕ} {σ : K →+* K}
    (hϖ : v ϖ = 1) (hfix : σ ϖ = ϖ) (n : ℕ) (g : GL (Fin h) K) (a : ℤ) :
    frobeniusDivisibility v m σ (ϖ : K)
        (GeneralLinearGroup.coefficientLattice (superbasicElement n ϖ * g)) (a + n) =
      frobeniusDivisibility v m σ (ϖ : K) (GeneralLinearGroup.coefficientLattice g) a := by
  rw [GeneralLinearGroup.coefficientLattice_mul_left, mulVecLin_superbasicElement,
    frobeniusDivisibility_map_superbasicFrobenius hϖ hfix]

/-! ### Extended semi-modules on every determinant component -/

/-- The label `(A(M) - d, φ_M(· + d))` of a lattice `M = g O^h` in the determinant component `d`
equals the label of `b_n M` in the component `d + n`. -/
private theorem shift_label_iff {m : ℕ} {σ : K →+* K} {μ : Fin h → ℕ} (hϖ : v ϖ = 1)
    (hfix : σ ϖ = ϖ) (n : ℕ) (g : GL (Fin h) K) (d : ℤ) (E : ExtendedSemiModule m h μ) :
    letI M : GL (Fin h) K → Submodule (AddValuation.toValuation v).integer (Fin h → K) :=
      GeneralLinearGroup.coefficientLattice
    (E.A = -(d + n) +ᵥ leadingIndices v (M (superbasicElement n ϖ * g) : Set (Fin h → K)) ∧
        E.φ = fun a => frobeniusDivisibility v m σ (ϖ : K) (M (superbasicElement n ϖ * g))
          (a + (d + n))) ↔
      (E.A = -d +ᵥ leadingIndices v (M g : Set (Fin h → K)) ∧
        E.φ = fun a => frobeniusDivisibility v m σ (ϖ : K) (M g) (a + d)) := by
  simp only [leadingIndices_coefficientLattice_superbasicElement_mul hϖ, vadd_vadd, neg_add_rev,
    neg_add_cancel_comm, ← add_assoc,
    frobeniusDivisibility_coefficientLattice_superbasicElement_mul hϖ hfix]

/-- **The extended semi-module of a point in any determinant component** ([Vie06, §§2, 4]). Let
`σ` be surjective, preserve `v` and fix `ϖ`, and let `v(ϖ) = 1`. Let the coset of `g` lie in the
affine Deligne–Lusztig locus of the superbasic element `b` and `ϖ^μ`, in the determinant component
`v(det g) = d`. Then there is a unique extended semi-module for `μ` whose semi-module is the set of
leading indices of `M = g O^h` translated by `-d`, and whose function is `a ↦ φ_M(a + d)`. -/
theorem existsUnique_extendedSemiModule_of_mem_of_valuation_det_eq {m : ℕ} {σ : K →+* K}
    {μ : Fin h → ℕ} (hσ : ∀ c, v (σ c) = v c) (hσs : Function.Surjective σ) (hϖ : v ϖ = 1)
    (hfix : σ ϖ = ϖ) {g : GL (Fin h) K} {d : ℤ} (hdet : v (g : Matrix (Fin h) (Fin h) K).det = d)
    (hg : (g : GL (Fin h) K ⧸ (GeneralLinearGroup.map (n := Fin h)
        (algebraMap (AddValuation.toValuation v).integer K)).range) ∈
      affineDeligneLusztigPoints (GeneralLinearGroup.map σ) _ (superbasicElement m ϖ)
        (GeneralLinearGroup.diagonal fun i => ϖ ^ μ i)) :
    letI M : Submodule (AddValuation.toValuation v).integer (Fin h → K) :=
      GeneralLinearGroup.coefficientLattice g
    ∃! E : ExtendedSemiModule m h μ, E.A = -d +ᵥ leadingIndices v (M : Set (Fin h → K)) ∧
      E.φ = fun a => frobeniusDivisibility v m σ (ϖ : K) M (a + d) := by
  -- Translating by `b_n^{±1}` moves `g` to the determinant-zero component without changing its
  -- label, and the locus is stable under `b_n`.
  have hJ (n : ℕ) := superbasicElement_mem_stabilizer (h := h) hfix m n
  have hX (j : GL (Fin h) K) (hj : j ∈ @MulAction.stabilizer _ _ _
      (GeneralLinearGroup.map σ).twistedConjAction (superbasicElement m ϖ)) :
      ((j * g : GL (Fin h) K) : GL (Fin h) K ⧸ (GeneralLinearGroup.map (n := Fin h)
        (algebraMap (AddValuation.toValuation v).integer K)).range) ∈
      affineDeligneLusztigPoints (GeneralLinearGroup.map σ) _ (superbasicElement m ϖ)
        (GeneralLinearGroup.diagonal fun i => ϖ ^ μ i) := by
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe]
    exact (smul_mem_affineDeligneLusztigPoints_iff_of_mem_stabilizer hj _ _).mpr hg
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · -- `g = b_n g'` with `g'` in the determinant-zero component.
    set g' := (superbasicElement n ϖ)⁻¹ * g
    have hg' : g = superbasicElement n ϖ * g' := (mul_inv_cancel_left _ _).symm
    have hdet' : v (g' : Matrix (Fin h) (Fin h) K).det = 0 := by
      rw [hg', valuation_det_superbasicElement_mul, hϖ, nsmul_one, ← WithTop.coe_natCast] at hdet
      exact (WithTop.add_left_inj WithTop.coe_ne_top).mp (hdet.trans (add_zero _).symm)
    have key := existsUnique_extendedSemiModule_of_mem hσ hσs hϖ hdet'
      (hX _ (Subgroup.inv_mem _ (hJ n)))
    rw [hg']
    refine (existsUnique_congr fun E => ?_).mp key
    rw [← zero_add (n : ℤ), shift_label_iff hϖ hfix, neg_zero, zero_vadd]
    simp only [add_zero]
  · -- `b_n g` lies in the determinant-zero component.
    have hdet' : v ((superbasicElement n ϖ * g : GL (Fin h) K) : Matrix (Fin h) (Fin h) K).det =
        0 := by
      rw [valuation_det_superbasicElement_mul, hdet, hϖ, nsmul_one, ← WithTop.coe_natCast,
        ← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]
    have key := existsUnique_extendedSemiModule_of_mem hσ hσs hϖ hdet' (hX _ (hJ n))
    refine (existsUnique_congr fun E => ?_).mp key
    rw [← shift_label_iff hϖ hfix n g, neg_add_cancel, neg_zero, zero_vadd]
    simp only [add_zero]

/-! ### The classification over any ring of integers -/

section Integers

open ProjectiveLattice

variable {R : Type*} [CommRing R] [Algebra R K] [FaithfulSMul R K] {m : ℕ} {σ : K →+* K}
  {μ : Fin h → ℕ} {ϖ : R}

/-- **The extended semi-module of a lattice over any ring of integers.** The same statement as
`TauCeti.ADLV.existsUnique_extendedSemiModule_of_mem_of_valuation_det_eq` for the lattice `g R^h`
over any ring `R` of integers of `v`, in terms of `Submodule.superbasicPhi`: the lattice is stable
under `bσ`, and exactly one extended semi-module for `μ` has the function `a ↦ φ_M(a + d)`. -/
theorem existsUnique_extendedSemiModule_superbasicPhi
    (hR : (AddValuation.toValuation v).Integers R) (hσ : ∀ c, v (σ c) = v c)
    (hσs : Function.Surjective σ) (hϖ : v (algebraMap R K ϖ) = 1)
    (hξ : IsUnit (algebraMap R K ϖ)) (hfix : σ (algebraMap R K ϖ) = algebraMap R K ϖ)
    {g : GL (Fin h) K} {d : ℤ} (hdet : v (g : Matrix (Fin h) (Fin h) K).det = d)
    (hg : (g : GL (Fin h) K ⧸ (GeneralLinearGroup.map (n := Fin h) (algebraMap R K)).range) ∈
      affineDeligneLusztigPoints (GeneralLinearGroup.map σ) _ (superbasicElement m hξ.unit)
        (GeneralLinearGroup.diagonal fun i => hξ.unit ^ μ i)) :
    (∀ x ∈ g • standard R K (Fin h),
      superbasicFrobenius m σ (algebraMap R K ϖ) x ∈ g • standard R K (Fin h)) ∧
    ∃! E : ExtendedSemiModule m h μ, E.φ = fun a ↦
      (g • standard R K (Fin h)).toSubmodule.superbasicPhi v σ ϖ m (a + d) := by
  let O := (AddValuation.toValuation v).integer
  have hrange : (GeneralLinearGroup.map (n := Fin h) (algebraMap R K)).range =
      (GeneralLinearGroup.map (algebraMap O K)).range := by
    have hmap : GeneralLinearGroup.map (n := Fin h) (algebraMap R K) =
        (GeneralLinearGroup.map (algebraMap O K)).comp
          (GeneralLinearGroup.mapEquiv (Fin h) hR.equivInteger).toMonoidHom := by
      ext g i j
      exact (hR.coe_equivInteger_apply _).symm
    rw [hmap, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr (MulEquiv.surjective _),
      ← MonoidHom.range_eq_map]
  rw [hrange] at hg
  have hcarrier : ((g • standard R K (Fin h)).toSubmodule : Set (Fin h → K)) =
      (GeneralLinearGroup.coefficientLattice g : Submodule O (Fin h → K)) := by
    rw [GeneralLinearGroup.toSubmodule_smul_standard_eq_coefficientLattice]
    ext x
    simp only [SetLike.mem_coe, GeneralLinearGroup.mem_coefficientLattice_iff]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨hR.equivInteger ∘ y, hy ▸ congrArg _ (funext fun i ↦ ?_)⟩,
      fun ⟨y, hy⟩ ↦ ⟨hR.equivInteger.symm ∘ y, hy ▸ congrArg _ (funext fun i ↦ ?_)⟩⟩
    · exact hR.coe_equivInteger_apply _
    · exact hR.algebraMap_equivInteger_symm_apply _
  have hmem (x : Fin h → K) : x ∈ g • standard R K (Fin h) ↔
      x ∈ (GeneralLinearGroup.coefficientLattice g : Submodule O (Fin h → K)) :=
    Set.ext_iff.mp hcarrier x
  have hH := (hasHodgeType_coefficientLattice_iff hσ hσs).mpr hg
  rw [mulVecSemilinear_superbasicElement] at hH
  have hstab (x) (hx : x ∈ g • standard R K (Fin h)) :
      superbasicFrobenius m σ (algebraMap R K ϖ) x ∈ g • standard R K (Fin h) :=
    (hmem _).mpr (hH.apply_mem hσ (zero_le_one.trans_eq hϖ.symm) ((hmem x).mp hx))
  have hbdd := Submodule.FG.bddBelow_leadingIndices (v := v)
    (g • standard R K (Fin h)).fg fun r ↦ by
      rw [← Algebra.algebraMap_eq_smul_one, ← AddValuation.mem_integer_toValuation_iff,
        Valuation.mem_integer_iff]
      exact hR.map_le_one r
  refine ⟨hstab, ?_⟩
  obtain ⟨E, hE, -⟩ := existsUnique_extendedSemiModule_of_mem_of_valuation_det_eq hσ hσs hϖ hfix
    hdet hg
  have hφ := Submodule.superbasicPhi_eq_frobeniusDivisibility (m := m) hϖ hσ hbdd hstab hcarrier
  rw [hφ]
  exact ⟨E, hE.2, fun E' h ↦ ExtendedSemiModule.ext (h.trans hE.2.symm)⟩

end Integers

end TauCeti.ADLV
