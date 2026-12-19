/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.AcyclicHomotopy
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import TauCeti.Algebra.MonoidAlgebra.TensorProduct
public import TauCeti.Algebra.Homology.Contraction.Linear.Homology.Equiv
public import TauCeti.Algebra.Homology.Contraction.Linear.TensorProduct

/-!
# Acyclicity away from the minimum for products of twisted complexes over group algebras

Let `A` be an algebra over a commutative ring `R` with an augmentation `ε : A → R`, let `P` be a
finite set graded by `ind`, and let `a : P → P → A` be a matrix with entries only from a generator
to one of index one less. With coefficients in `A` itself, trivially graded and with zero
differential, the twisted differential of `a` is `(D v) y = Σ_x v x * a x y` on `P → A`. Say that
it is *acyclic away from* a generator `q` of minimal index if every cycle `v` whose coefficient at
`q` has augmentation zero is a boundary. Over the group algebra `R[π₁(Y, y₀)]` of an aspherical
space, this is the hypothesis `hres` to which the fibration theorem of DG Morse homology reduces (in
the namespace `TauCeti.IsAdaptedPseudoGradient`,
`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_groupAlgebra` and its
variants), and a product of bases leads to the Koszul tensor product of two such complexes.

This file proves that acyclicity away from the minimum passes to that tensor product. For matrices
`a` over `R[G]` on `P` and `b` over `R[H]` on `Q`, the **tensor matrix**
(`TauCeti.monoidAlgebraTensorMatrix`) over `R[G × H]` on `P × Q` has the entry `a x x'` from
`(x, y)` to `(x', y)`, read through `G → G × H`, the entry `(-1) ^ ind x • b y y'` from `(x, y)`
to `(x, y')`, read through `H → G × H`, and no other entries. If `a` is acyclic away from `q`, and
`b` squares to zero, has entries of augmentation zero into a generator `q'` of minimal index and is
acyclic away from `q'`, then the tensor matrix is acyclic away from `(q, q')`
(`TauCeti.exists_twistedDifferential_monoidAlgebraTensorMatrix_eq`).

The proof has two steps.

* **A contracting homotopy.** Since a group algebra is free as an `R`-module, the complex
  `Q → R[H]` of `b` contracts onto the generator `q'` through an `R`-linear map `h` raising the
  index by one, `D h + h D = id - ε(· q') e_q'`
  (`TauCeti.exists_twistedDifferential_homotopy_of_acyclic`).
* **The tensor product.** `MonoidAlgebra.piTensorEquiv`, built from Mathlib's
  `MonoidAlgebra.tensorEquiv`, identifies `(P → R[G]) ⊗[R] (Q → R[H])` with `P × Q → R[G × H]`,
  carrying the Koszul differential `D_a ⊗ 1 + τ ⊗ D_b`, for the Koszul twist `τ` of the grading
  of `P → R[G]` with `x` in degree `-ind x`, to the twisted differential of the tensor matrix
  (`TauCeti.twistedDifferential_monoidAlgebraTensorMatrix_piTensorEquiv`).
  Tensoring the contraction of the second factor with the first
  (`TauCeti.LinearContraction.lTensor`) contracts the tensor product onto `(P → R[G]) ⊗[R] R`,
  where the twisted differential of `a` is acyclic away from `q`, and a cycle whose projection is
  a boundary is a boundary (`TauCeti.LinearContraction.exists_dM_eq_of_proj_eq_dN`).

Only the second factor needs the homotopy; the first needs only its grading and acyclicity.

## Main definitions

* `TauCeti.monoidAlgebraTensorMatrix`: the matrix over `R[G × H]` of the Koszul tensor product.

## Main results

* `TauCeti.twistedDifferential_monoidAlgebraTensorMatrix_piTensorEquiv`: under
  `MonoidAlgebra.piTensorEquiv`, the twisted differential of the tensor matrix is the Koszul
  differential of the tensor product.
* `TauCeti.exists_twistedDifferential_monoidAlgebraTensorMatrix_eq`: the tensor matrix of two
  matrices acyclic away from their minima is acyclic away from the pair of minima.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7.
* C. Weibel, *An Introduction to Homological Algebra*, Section 2.7, for the tensor product of
  complexes and its Koszul sign.
-/

public section

noncomputable section

open TensorProduct

namespace TauCeti

section Product

open _root_.MonoidAlgebra

variable {R : Type*} [CommRing R] {G H : Type*} [Monoid G] [Monoid H]
  {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

/-- **The matrix of the Koszul tensor product** of a matrix `a` over `R[G]` on `P`, graded by
`ind`, and a matrix `b` over `R[H]` on `Q`. It is the matrix over `R[G × H]` on `P × Q` whose entry
from `(x, y)` to `(x', y)` is `a x x'`, read through `G → G × H`, whose entry from `(x, y)` to
`(x, y')` is `(-1) ^ ind x • b y y'`, read through `H → G × H`, and whose other entries vanish;
on the diagonal the two contributions add. Its twisted complex is the tensor product of those of
`a` and `b` with the Koszul sign. -/
def monoidAlgebraTensorMatrix (ind : P → ℤ) (a : P → P → MonoidAlgebra R G)
    (b : Q → Q → MonoidAlgebra R H) : P × Q → P × Q → MonoidAlgebra R (G × H) :=
  fun x y ↦ (if x.2 = y.2 then mapDomainRingHom R (MonoidHom.inl G H) (a x.1 y.1) else 0) +
    if x.1 = y.1 then (ind x.1).negOnePow • mapDomainRingHom R (MonoidHom.inr G H) (b x.2 y.2)
    else 0

omit [Fintype P] [Fintype Q] in
theorem monoidAlgebraTensorMatrix_apply (ind : P → ℤ) (a : P → P → MonoidAlgebra R G)
    (b : Q → Q → MonoidAlgebra R H) (x y : P × Q) :
    monoidAlgebraTensorMatrix ind a b x y =
      (if x.2 = y.2 then mapDomainRingHom R (MonoidHom.inl G H) (a x.1 y.1) else 0) +
        if x.1 = y.1 then (ind x.1).negOnePow • mapDomainRingHom R (MonoidHom.inr G H) (b x.2 y.2)
        else 0 :=
  (rfl)

/-- **The twisted complex of the tensor matrix is the Koszul tensor product.** Under
`MonoidAlgebra.piTensorEquiv`, the twisted differential of `TauCeti.monoidAlgebraTensorMatrix` is
the Koszul differential `D_a ⊗ 1 + τ ⊗ D_b`, where `τ` is the Koszul twist of the grading of
`P → R[G]` with the generator `x` in degree `-ind x`. -/
theorem twistedDifferential_monoidAlgebraTensorMatrix_piTensorEquiv (ind : P → ℤ)
    (a : P → P → MonoidAlgebra R G) (b : Q → Q → MonoidAlgebra R H)
    (z : (P → MonoidAlgebra R G) ⊗[R] (Q → MonoidAlgebra R H)) :
    twistedDifferential (monoidAlgebraTensorMatrix ind a b) (trivialGrading R _) 0
        (piTensorEquiv R G H P Q z) =
      piTensorEquiv R G H P Q
        (((twistedDifferential a (trivialGrading R _) 0).rTensor _ +
          TensorProduct.map ((InternalGrading.ofDecomposition
              (twistedTotalGrading (trivialGrading R (MonoidAlgebra R G)) ind)).koszulTwist 1)
            (twistedDifferential b (trivialGrading R _) 0) :
          _ →ₗ[R] (P → MonoidAlgebra R G) ⊗[R] (Q → MonoidAlgebra R H)) z) := by
  suffices h : (piTensorEquiv R G H P Q).toLinearMap ∘ₗ
      ((twistedDifferential a (trivialGrading R _) 0).rTensor _ +
        TensorProduct.map ((InternalGrading.ofDecomposition
            (twistedTotalGrading (trivialGrading R (MonoidAlgebra R G)) ind)).koszulTwist 1)
          (twistedDifferential b (trivialGrading R _) 0)) =
      twistedDifferential (monoidAlgebraTensorMatrix ind a b) (trivialGrading R _) 0 ∘ₗ
        (piTensorEquiv R G H P Q).toLinearMap from (LinearMap.congr_fun h z).symm
  refine TensorProduct.ext' fun v w ↦ funext fun ⟨x', y'⟩ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.rTensor_tmul, map_tmul,
    map_add, Pi.add_apply, LinearEquiv.coe_toLinearMap, piTensorEquiv_tmul,
    twistedDifferential_trivialGrading_apply, LinearMap.zero_apply, zero_add, op_smul_eq_mul,
    koszulTwist_twistedTotalGrading_trivialGrading_apply,
    Fintype.sum_prod_type, monoidAlgebraTensorMatrix_apply, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun x y ↦ if x = x' then _ else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, tensorEquiv_tmul]
  congr 1
  · rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_mul, mul_assoc, mul_assoc, (commute_mapDomainRingHom_inl_inr _ _).eq]
  · rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Units.smul_def, map_zsmul, map_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]

/-- Under `piTensorEquiv`, the augmentation at `(q, q')` is the product of the augmentations at `q`
and at `q'`. -/
private theorem augmentation_piTensorEquiv (q : P) (q' : Q)
    (z : (P → MonoidAlgebra R G) ⊗[R] (Q → MonoidAlgebra R H)) :
    augmentation R (G × H) (piTensorEquiv R G H P Q z (q, q')) =
      augmentation R G (TensorProduct.rid R _
        ((augmentationLinearMap R H ∘ₗ LinearMap.proj q').lTensor _ z) q) := by
  suffices h : augmentationLinearMap R (G × H) ∘ₗ LinearMap.proj (q, q') ∘ₗ
      (piTensorEquiv R G H P Q).toLinearMap =
      augmentationLinearMap R G ∘ₗ LinearMap.proj q ∘ₗ (TensorProduct.rid R _).toLinearMap ∘ₗ
        (augmentationLinearMap R H ∘ₗ LinearMap.proj q').lTensor _ by
    simpa using LinearMap.congr_fun h z
  refine TensorProduct.ext' fun v w ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_proj,
    Function.eval, piTensorEquiv_tmul, augmentation_tensorEquiv_tmul,
    augmentationLinearMap_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Pi.smul_apply,
    augmentation_smul]
  exact mul_comm _ _

/-- **Acyclicity away from the minimum passes to the Koszul tensor product.** Let `a` be a matrix
over `R[G]` on a finite set `P` graded by `ind`, with entries only from a generator to one of index
one less, whose twisted complex is acyclic away from `q`: every cycle whose coefficient at `q` has
augmentation zero is a boundary. Let `b` be a matrix over `R[H]` on a finite set `Q` graded by
`ind'`, with entries only from a generator to one of index one less and squaring to zero, `q'` a
generator of minimal index, at which every entry `b y q'` has augmentation zero, and suppose that
its twisted complex is acyclic away from `q'`. Then the twisted complex of the tensor matrix
(`TauCeti.monoidAlgebraTensorMatrix`) over `R[G × H]` is acyclic away from `(q, q')`. -/
theorem exists_twistedDifferential_monoidAlgebraTensorMatrix_eq {ind : P → ℤ} {ind' : Q → ℤ}
    {a : P → P → MonoidAlgebra R G} {b : Q → Q → MonoidAlgebra R H}
    (hgr : ∀ x y, ind y + 1 ≠ ind x → a x y = 0) {q : P}
    (ha : ∀ v : P → MonoidAlgebra R G, twistedDifferential a (trivialGrading R _) 0 v = 0 →
      augmentation R G (v q) = 0 → ∃ w, twistedDifferential a (trivialGrading R _) 0 w = v)
    (hgr' : ∀ x y, ind' y + 1 ≠ ind' x → b x y = 0) (hsq' : ∀ x z, ∑ y, b x y * b y z = 0)
    {q' : Q} (hq' : ∀ y, ind' q' ≤ ind' y) (hm' : ∀ y, augmentation R H (b y q') = 0)
    (hb : ∀ w : Q → MonoidAlgebra R H, twistedDifferential b (trivialGrading R _) 0 w = 0 →
      augmentation R H (w q') = 0 → ∃ w', twistedDifferential b (trivialGrading R _) 0 w' = w)
    (v : P × Q → MonoidAlgebra R (G × H))
    (hv : twistedDifferential (monoidAlgebraTensorMatrix ind a b) (trivialGrading R _) 0 v = 0)
    (hvq : augmentation R (G × H) (v (q, q')) = 0) :
    ∃ w, twistedDifferential (monoidAlgebraTensorMatrix ind a b) (trivialGrading R _) 0 w = v := by
  set Da := twistedDifferential a (trivialGrading R (MonoidAlgebra R G)) 0
  set Db := twistedDifferential b (trivialGrading R (MonoidAlgebra R H)) 0
  -- The contraction of the second factor onto `R`, from the augmentation as an algebra map.
  set ε : MonoidAlgebra R H →ₐ[R] R := lift R R H 1
  have hε : ∀ p, ε p = augmentation R H p := fun p ↦ by simp [ε, lift_one_apply]
  obtain ⟨h, hh, -⟩ := exists_twistedDifferential_homotopy_of_acyclic ε hgr' hsq' hq'
    (by simpa [hε] using hm') (by simpa [hε] using hb)
  let c : LinearContraction Db (0 : Module.End R R) :=
    { incl := LinearMap.toSpanSingleton R _ (Pi.single q' 1)
      proj := augmentationLinearMap R H ∘ₗ LinearMap.proj q'
      homotopy := h
      dM_comp_incl := LinearMap.ext_ring <| funext fun y ↦ by
        simpa [Db, Pi.single_apply] using hgr' q' y fun h ↦ by have := hq' y; omega
      proj_comp_dM := LinearMap.ext fun w ↦ by simp [Db, hm']
      proj_comp_incl := LinearMap.ext_ring (by simp)
      dM_comp_homotopy_add_homotopy_comp_dM := LinearMap.ext fun w ↦ by simpa [hε] using hh w }
  -- Tensored with the first factor, it contracts the tensor product onto `(P → R[G]) ⊗ R`.
  set c' := c.lTensor (isHomogeneous_twistedDifferential_trivialGrading (R := R) hgr)
  set e := piTensorEquiv R G H P Q
  have hrid : ∀ y, TensorProduct.rid R _
      ((Da.rTensor R + TensorProduct.map ((InternalGrading.ofDecomposition
          (twistedTotalGrading (trivialGrading R (MonoidAlgebra R G)) ind)).koszulTwist 1) 0 :
        (P → MonoidAlgebra R G) ⊗[R] R →ₗ[R] (P → MonoidAlgebra R G) ⊗[R] R) y) =
      Da (TensorProduct.rid R _ y) := by
    have : (TensorProduct.rid R (P → MonoidAlgebra R G)).toLinearMap ∘ₗ
        (Da.rTensor R + TensorProduct.map ((InternalGrading.ofDecomposition
          (twistedTotalGrading (trivialGrading R (MonoidAlgebra R G)) ind)).koszulTwist 1) 0) =
        Da ∘ₗ (TensorProduct.rid R (P → MonoidAlgebra R G)).toLinearMap :=
      TensorProduct.ext' fun u r ↦ by simp
    exact LinearMap.congr_fun this
  have hx : (Da.rTensor _ + TensorProduct.map ((InternalGrading.ofDecomposition
      (twistedTotalGrading (trivialGrading R (MonoidAlgebra R G)) ind)).koszulTwist 1) Db :
      (P → MonoidAlgebra R G) ⊗[R] (Q → MonoidAlgebra R H) →ₗ[R]
        (P → MonoidAlgebra R G) ⊗[R] (Q → MonoidAlgebra R H)) (e.symm v) = 0 :=
    e.injective (by
      rw [← twistedDifferential_monoidAlgebraTensorMatrix_piTensorEquiv,
        LinearEquiv.apply_symm_apply, hv, map_zero])
  -- The projection of `e⁻¹ v` is, through `rid`, a cycle of `a` of augmentation zero at `q`.
  obtain ⟨w, hw⟩ := ha (TensorProduct.rid R _ (c'.proj (e.symm v)))
    (by rw [← hrid, ← c'.proj_dM_apply, hx, map_zero, map_zero])
    (by
      rw [← hvq, ← LinearEquiv.apply_symm_apply e v, augmentation_piTensorEquiv,
        LinearEquiv.apply_symm_apply]
      simp only [c', c, LinearContraction.lTensor_proj])
  obtain ⟨z', hz'⟩ := c'.exists_dM_eq_of_proj_eq_dN hx (y := (TensorProduct.rid R _).symm w)
    ((TensorProduct.rid R _).injective (by rw [hrid, LinearEquiv.apply_symm_apply, hw]))
  exact ⟨e z', by
    rw [twistedDifferential_monoidAlgebraTensorMatrix_piTensorEquiv, hz',
      LinearEquiv.apply_symm_apply]⟩

end Product

end TauCeti
