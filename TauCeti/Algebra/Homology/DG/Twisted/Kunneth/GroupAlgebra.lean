/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Linear.Homology.Equiv
public import TauCeti.Algebra.Homology.Contraction.Linear.TensorProduct
public import TauCeti.Algebra.Homology.DG.Twisted.AcyclicHomotopy
public import TauCeti.Algebra.MonoidAlgebra.Prod
public import TauCeti.Algebra.MonoidAlgebra.TensorProduct

/-!
# Acyclicity of tensor products of twisted complexes over group algebras

Let `m` be a matrix on a finite set `P` graded by `ind`, with entries in the monoid algebra
`R[G]`, which squares to zero and has entries only from a generator to one of index one less. Its
twisted complex with coefficients in `R[G]` itself, concentrated in degree `0`, is the module
`P → R[G]` with the differential `(D v) y = Σ_x v x * m x y`
(`TauCeti.twistedDifferential_trivialGrading_zero_apply`), which squares to zero
(`TauCeti.twistedDifferential_twistedDifferential_trivialGrading_zero`). Over an aspherical space
this is the complex over the group ring `R[π₁]` to which the truncation reduces the DG Morse complex
with coefficients in the loop chains, and the hypothesis of the fibration theorem there is that it
is *acyclic away from a minimum* `q`: every cycle `v` whose coefficient at `q` has augmentation
zero is a boundary. This condition alone does not make the complex a resolution. When moreover
`q` is a cycle and the entries of `m` into `q` have augmentation zero, taking the augmentation
`ε` of the coefficient at `q` is a chain map onto `R`, vanishing on boundaries and sending the
generator `q` to `1`, and acyclicity away from `q` then says that it identifies the homology with
`R`. With `q` of least index, the complex is then a free resolution of the trivial module `R`, as
the cellular chains of a contractible universal cover are.

Given two such matrices `m₁` on `P₁` over `R[G₁]` and `m₂` on `P₂` over `R[G₂]`, their **tensor
product** is the matrix on `P₁ × P₂` over `R[G₁ × G₂]`
(`TauCeti.tensorGroupAlgebraMatrix`) whose entry from `(p, q)` to `(p', q)` is the image of
`m₁ p p'` under `G₁ → G₁ × G₂`, whose entry from `(p, q)` to `(p, q')` is `(-1) ^ ind₁ p` times
the image of `m₂ q q'` under `G₂ → G₁ × G₂`, and whose other entries vanish
(`TauCeti.tensorGroupAlgebraMatrix_apply`). Its differential is the tensor differential
`D₁ ⊗ 1 + (-1) ^ ind₁ ⊗ D₂` (`TauCeti.sum_mul_tensorGroupAlgebraMatrix`), and it again
squares to zero (`TauCeti.sum_tensorGroupAlgebraMatrix_mul_tensorGroupAlgebraMatrix`). This is
the matrix of the product of two Morse functions, read in the group ring of the product of the
fundamental groups.

The main theorem is a Künneth statement for acyclicity away from a minimum: if the twisted
complexes of `m₁` and `m₂` are acyclic away from `q₁` and `q₂`, where `q₂` is a cycle, as a
generator of least index is, and the entries of `m₂` into `q₂` have augmentation zero, then the
twisted complex of the tensor product is acyclic away from `(q₁, q₂)`
(`TauCeti.exists_twistedDifferential_tensorGroupAlgebraMatrix_eq`). The conditions at the minimum
pass to `(q₁, q₂)` (`TauCeti.tensorGroupAlgebraMatrix_mk_eq_zero`,
`TauCeti.augmentation_tensorGroupAlgebraMatrix_mk_eq_zero`), so the statement can be iterated over
finitely many factors.

The proof does not identify the homology of the tensor product. Projecting the coefficient at
`q₂` along `G₁ × G₂ → G₁` is a chain map onto the complex of `m₁`, with a section that puts a
function on `P₁` at `q₂`. A cycle `v` is thus the boundary of the section of a primitive of its
projection, which exists by the hypothesis on `m₁`, plus a cycle with zero projection. A cycle `u`
with zero projection is a boundary by downward induction on the largest index in the first factor
on which it is supported. At that index `k`, each row `q ↦ u (p, q)` with `ind₁ p = k` is a cycle
of `m₂` with coefficients in `R[G₁ × G₂]`. Through the ring isomorphism
`R[G₁ × G₂] ≅ R[G₂][G₁]` (`MonoidAlgebra.curryRingEquiv`), the coefficient of each element of
`G₁` in it is a cycle over `R[G₂]`, acyclic away from `q₂`, so it is a boundary over `R[G₂]`, and
so is the row. Subtracting the boundary of these primitives lowers the largest index.

A second form of the main theorem
(`TauCeti.exists_twistedDifferential_tensorGroupAlgebraMatrix_eq_of_forall_le`) drops the
hypothesis that `m₁` squares to zero, asking instead that `m₂` has entries only from a generator to
one of index one less and that `q₂` has minimal index. Its proof has two steps.

* **A contracting homotopy.** Since a group algebra is free as an `R`-module, the complex
  `P₂ → R[G₂]` of `m₂` contracts onto the generator `q₂` through an `R`-linear map `h` raising the
  index by one, `D h + h D = id - ε(· q₂) e_q₂`
  (`TauCeti.exists_twistedDifferential_homotopy_of_acyclic`).
* **The tensor product.** `MonoidAlgebra.piTensorEquiv`, built from Mathlib's
  `MonoidAlgebra.tensorEquiv`, identifies `(P₁ → R[G₁]) ⊗[R] (P₂ → R[G₂])` with
  `P₁ × P₂ → R[G₁ × G₂]`, carrying the Koszul differential `D₁ ⊗ 1 + τ ⊗ D₂`, for the Koszul twist
  `τ` of the grading of `P₁ → R[G₁]` with `p` in degree `-ind₁ p`, to the twisted differential of
  the tensor product (`TauCeti.twistedDifferential_tensorGroupAlgebraMatrix_piTensorEquiv`).
  Tensoring the contraction of the second factor with the first
  (`TauCeti.LinearContraction.lTensor`) contracts the tensor product onto `(P₁ → R[G₁]) ⊗[R] R`,
  where the twisted differential of `m₁` is acyclic away from `q₁`, and a cycle whose projection
  is a boundary is a boundary (`TauCeti.LinearContraction.exists_dM_eq_of_proj_eq_dN`).

## Main definitions

* `TauCeti.tensorGroupAlgebraMatrix`: the tensor product of two matrices over monoid algebras.

## Main results

* `TauCeti.sum_mul_tensorGroupAlgebraMatrix`: the differential of the tensor product is
  `D₁ ⊗ 1 + (-1) ^ ind₁ ⊗ D₂`.
* `TauCeti.sum_tensorGroupAlgebraMatrix_mul_tensorGroupAlgebraMatrix`: the tensor product of
  matrices which square to zero squares to zero.
* `TauCeti.exists_twistedDifferential_tensorGroupAlgebraMatrix_eq`: the tensor product of twisted
  complexes acyclic away from minima is acyclic away from their pair.
* `TauCeti.twistedDifferential_tensorGroupAlgebraMatrix_piTensorEquiv`: under
  `MonoidAlgebra.piTensorEquiv`, the twisted differential of the tensor product is the Koszul
  differential `D₁ ⊗ 1 + τ ⊗ D₂`.
* `TauCeti.exists_twistedDifferential_tensorGroupAlgebraMatrix_eq_of_forall_le`: the same
  acyclicity without assuming that `m₁` squares to zero, for `q₂` of minimal index.
* `TauCeti.tensorGroupAlgebraMatrix_mk_eq_zero`,
  `TauCeti.augmentation_tensorGroupAlgebraMatrix_mk_eq_zero`: the pair of minima is again a cycle
  into which every entry has augmentation zero.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (the fibration theorem).
* K. S. Brown, *Cohomology of groups*, Graduate Texts in Mathematics 87, Springer, 1982, §V.1
  (tensor products of projective resolutions over group rings of products).
* C. Weibel, *An Introduction to Homological Algebra*, Section 2.7, for the tensor product of
  complexes and its Koszul sign.
-/

public section

noncomputable section

open MonoidAlgebra TensorProduct

namespace TauCeti

variable {R : Type*} [CommRing R]

variable {G₁ G₂ : Type*} [Monoid G₁] [Monoid G₂] {P₁ P₂ : Type*} [DecidableEq P₁]
  [DecidableEq P₂]

/-- **The tensor product of two matrices over monoid algebras.** For matrices `m₁` on `P₁` over
`R[G₁]` and `m₂` on `P₂` over `R[G₂]`, with `P₁` graded by `ind₁`, the matrix on `P₁ × P₂` over
`R[G₁ × G₂]` whose entry from `(p, q)` to `(p', q')` is the image of `m₁ p p'` if `q = q'`, plus
`(-1) ^ ind₁ p` times the image of `m₂ q q'` if `p = p'`, the images being taken along the
inclusions `G₁ → G₁ × G₂` and `G₂ → G₁ × G₂`. Its differential is the tensor differential
`D₁ ⊗ 1 + (-1) ^ ind₁ ⊗ D₂` with the Koszul sign. -/
def tensorGroupAlgebraMatrix (ind₁ : P₁ → ℤ) (m₁ : P₁ → P₁ → MonoidAlgebra R G₁)
    (m₂ : P₂ → P₂ → MonoidAlgebra R G₂) (x y : P₁ × P₂) : MonoidAlgebra R (G₁ × G₂) :=
  (if x.2 = y.2 then mapDomainRingHom R (MonoidHom.inl G₁ G₂) (m₁ x.1 y.1) else 0) +
    if x.1 = y.1 then
      (ind₁ x.1).negOnePow • mapDomainRingHom R (MonoidHom.inr G₁ G₂) (m₂ x.2 y.2)
    else 0

variable (ind₁ : P₁ → ℤ) (m₁ : P₁ → P₁ → MonoidAlgebra R G₁)
  (m₂ : P₂ → P₂ → MonoidAlgebra R G₂)

/-- The entries of the tensor product of two matrices over monoid algebras. -/
theorem tensorGroupAlgebraMatrix_apply (x y : P₁ × P₂) :
    tensorGroupAlgebraMatrix ind₁ m₁ m₂ x y =
      (if x.2 = y.2 then mapDomainRingHom R (MonoidHom.inl G₁ G₂) (m₁ x.1 y.1) else 0) +
        if x.1 = y.1 then
          (ind₁ x.1).negOnePow • mapDomainRingHom R (MonoidHom.inr G₁ G₂) (m₂ x.2 y.2)
        else 0 :=
  (rfl)

variable [Fintype P₁] [Fintype P₂]

/-- **The differential of the tensor product** is `D₁ ⊗ 1 + (-1) ^ ind₁ ⊗ D₂`: right
multiplication by the tensor product sends `v` to the function whose value at `(p', q')` is
`Σ_p v (p, q') * m₁ p p' + (-1) ^ ind₁ p' Σ_q v (p', q) * m₂ q q'`, with the entries mapped into
`R[G₁ × G₂]`. -/
theorem sum_mul_tensorGroupAlgebraMatrix (v : P₁ × P₂ → MonoidAlgebra R (G₁ × G₂))
    (y : P₁ × P₂) :
    ∑ x, v x * tensorGroupAlgebraMatrix ind₁ m₁ m₂ x y =
      ∑ p, v (p, y.2) * mapDomainRingHom R (MonoidHom.inl G₁ G₂) (m₁ p y.1) +
        (ind₁ y.1).negOnePow •
          ∑ q, v (y.1, q) * mapDomainRingHom R (MonoidHom.inr G₁ G₂) (m₂ q y.2) := by
  rw [Fintype.sum_prod_type]
  simp only [tensorGroupAlgebraMatrix_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    mul_smul_comm, Finset.smul_sum]
  congr 1
  · simp [Finset.sum_ite_eq']
  · rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq']

/-- **The tensor product of matrices which square to zero squares to zero**, provided the entries
of `m₁` join generators whose indices differ by one, so that the two mixed terms carry opposite
Koszul signs. -/
theorem sum_tensorGroupAlgebraMatrix_mul_tensorGroupAlgebraMatrix
    (hdeg₁ : ∀ x y, ind₁ y + 1 ≠ ind₁ x → m₁ x y = 0) (hsq₁ : ∀ x y, ∑ z, m₁ x z * m₁ z y = 0)
    (hsq₂ : ∀ x y, ∑ z, m₂ x z * m₂ z y = 0) (x y : P₁ × P₂) :
    ∑ z, tensorGroupAlgebraMatrix ind₁ m₁ m₂ x z * tensorGroupAlgebraMatrix ind₁ m₁ m₂ z y = 0 := by
  -- The terms in one factor only vanish since `m₁` and `m₂` square to zero.
  have h₁ : ∑ p, mapDomainRingHom R (MonoidHom.inl G₁ G₂) (m₁ x.1 p) *
      mapDomainRingHom R (MonoidHom.inl G₁ G₂) (m₁ p y.1) = 0 := by
    simp_rw [← map_mul, ← map_sum, hsq₁, map_zero]
  have h₂ : ∑ q, mapDomainRingHom R (MonoidHom.inr G₁ G₂) (m₂ x.2 q) *
      mapDomainRingHom R (MonoidHom.inr G₁ G₂) (m₂ q y.2) = 0 := by
    simp_rw [← map_mul, ← map_sum, hsq₂, map_zero]
  rw [sum_mul_tensorGroupAlgebraMatrix]
  simp only [tensorGroupAlgebraMatrix_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    smul_mul_assoc, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, ← Finset.smul_sum, h₁, h₂, ite_self, smul_zero, zero_add, add_zero]
  -- The two mixed terms cancel: their Koszul signs are opposite.
  by_cases hm : m₁ x.1 y.1 = 0
  · simp [hm]
  · have hind : ind₁ x.1 = ind₁ y.1 + 1 := by
      by_contra hne
      exact hm (hdeg₁ _ _ (Ne.symm hne))
    rw [(commute_mapDomainRingHom_inl_inr _ _).eq, hind, Int.negOnePow_succ, Units.neg_smul,
      neg_add_cancel]

omit [Fintype P₁] [Fintype P₂] in
/-- If `q₁` and `q₂` are cycles of `m₁` and `m₂`, with no entries out of them, then so is
`(q₁, q₂)` for the tensor product. -/
theorem tensorGroupAlgebraMatrix_mk_eq_zero {q₁ : P₁} {q₂ : P₂} (hq₁ : ∀ p, m₁ q₁ p = 0)
    (hq₂ : ∀ q, m₂ q₂ q = 0) (y : P₁ × P₂) :
    tensorGroupAlgebraMatrix ind₁ m₁ m₂ (q₁, q₂) y = 0 := by
  simp [tensorGroupAlgebraMatrix_apply, hq₁, hq₂]

omit [Fintype P₁] [Fintype P₂] in
/-- If the entries of `m₁` into `q₁` and those of `m₂` into `q₂` have augmentation zero, then so
do the entries of the tensor product into `(q₁, q₂)`. -/
theorem augmentation_tensorGroupAlgebraMatrix_mk_eq_zero {q₁ : P₁} {q₂ : P₂}
    (hε₁ : ∀ p, augmentation R G₁ (m₁ p q₁) = 0) (hε₂ : ∀ q, augmentation R G₂ (m₂ q q₂) = 0)
    (x : P₁ × P₂) :
    augmentation R (G₁ × G₂) (tensorGroupAlgebraMatrix ind₁ m₁ m₂ x (q₁, q₂)) = 0 := by
  simp only [tensorGroupAlgebraMatrix_apply, map_add, apply_ite (augmentation R (G₁ × G₂)),
    map_zero, Units.smul_def, map_zsmul, ← RingHom.comp_apply,
    augmentation_comp_mapDomainRingHom, hε₁, hε₂, smul_zero, ite_self, add_zero]

/-! ### Slicing along the first factor -/

omit [DecidableEq P₂] in
/-- A cycle of `m₂` with coefficients in `R[G₁ × G₂]` whose coefficient at `q₂` projects to zero
along `G₁ × G₂ → G₁` is a boundary, if the complex of `m₂` over `R[G₂]` is acyclic away from
`q₂`: its coefficients under `R[G₁ × G₂] ≅ R[G₂][G₁]` are cycles over `R[G₂]`. -/
private theorem exists_sum_mul_mapDomain_inr_eq {q₂ : P₂}
    (hres₂ : ∀ v : P₂ → MonoidAlgebra R G₂,
      twistedDifferential m₂ (trivialGrading R (MonoidAlgebra R G₂)) 0 v = 0 →
        augmentation R G₂ (v q₂) = 0 →
          ∃ w, twistedDifferential m₂ (trivialGrading R (MonoidAlgebra R G₂)) 0 w = v)
    (v : P₂ → MonoidAlgebra R (G₁ × G₂))
    (hv : ∀ y, ∑ x, v x * mapDomainRingHom R (MonoidHom.inr G₁ G₂) (m₂ x y) = 0)
    (hvq : mapDomainRingHom R (MonoidHom.fst G₁ G₂) (v q₂) = 0) :
    ∃ w : P₂ → MonoidAlgebra R (G₁ × G₂),
      ∀ y, ∑ x, w x * mapDomainRingHom R (MonoidHom.inr G₁ G₂) (m₂ x y) = v y := by
  classical
  -- The coefficient of `g` of the image of a sum of right multiples.
  have hcoeff (w : P₂ → MonoidAlgebra R (G₁ × G₂)) (y : P₂) (g : G₁) :
      (curryRingEquiv (∑ x, w x * mapDomainRingHom R (MonoidHom.inr G₁ G₂) (m₂ x y))).coeff g =
        ∑ x, (curryRingEquiv (w x)).coeff g * m₂ x y := by
    simp only [map_sum, map_mul, curryRingEquiv_mapDomainRingHom_inr, coeff_sum, sum_apply,
      coeff_mul_single_one]
  -- Every coefficient of `v` is a boundary over `R[G₂]`.
  have hslice (g : G₁) : ∃ W : P₂ → MonoidAlgebra R G₂,
      ∀ y, ∑ x, W x * m₂ x y = (curryRingEquiv (v y)).coeff g := by
    obtain ⟨W, hW⟩ := hres₂ (fun x ↦ (curryRingEquiv (v x)).coeff g)
      (funext fun y ↦ by
        rw [twistedDifferential_trivialGrading_zero_apply, ← hcoeff, hv y, map_zero, coeff_zero,
          zero_apply, Pi.zero_apply])
      (by rw [augmentation_coeff_curryRingEquiv, hvq, coeff_zero, zero_apply])
    exact ⟨W, fun y ↦ by rw [← twistedDifferential_trivialGrading_zero_apply (R := R), hW]⟩
  choose W hW using hslice
  -- Reassemble the primitives over the finitely many elements of `G₁` that occur.
  set S : Finset G₁ := Finset.univ.biUnion fun y ↦ (curryRingEquiv (v y)).coeff.support
  refine ⟨fun x ↦ curryRingEquiv.symm (∑ g ∈ S, single g (W g x)), fun y ↦
    curryRingEquiv.injective ?_⟩
  have hS : (curryRingEquiv (v y)).coeff.support ⊆ S :=
    Finset.subset_biUnion_of_mem (fun y ↦ (curryRingEquiv (v y)).coeff.support)
      (Finset.mem_univ y)
  conv_rhs => rw [← sum_coeff_single (curryRingEquiv (v y)),
    Finsupp.sum_of_support_subset _ hS _ fun _ _ ↦ single_zero _]
  simp only [map_sum, map_mul, RingEquiv.apply_symm_apply, curryRingEquiv_mapDomainRingHom_inr,
    Finset.sum_mul, single_mul_single, mul_one]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← hW g y]
  exact (map_sum (singleAddHom g) _ _).symm

/-! ### The projection onto the first factor and its section -/

/-- The coefficient at `q₂` of a function on `P₁ × P₂`, projected along `G₁ × G₂ → G₁`. -/
private def tensorProj (q₂ : P₂) (v : P₁ × P₂ → MonoidAlgebra R (G₁ × G₂)) (p : P₁) :
    MonoidAlgebra R G₁ :=
  mapDomainRingHom R (MonoidHom.fst G₁ G₂) (v (p, q₂))

/-- A function on `P₁` placed at `q₂`, mapped along `G₁ → G₁ × G₂`. -/
private def tensorSect (q₂ : P₂) (f : P₁ → MonoidAlgebra R G₁) (x : P₁ × P₂) :
    MonoidAlgebra R (G₁ × G₂) :=
  if x.2 = q₂ then mapDomainRingHom R (MonoidHom.inl G₁ G₂) (f x.1) else 0

omit [DecidableEq P₁] [DecidableEq P₂] [Fintype P₁] [Fintype P₂] in
private theorem tensorProj_sub (q₂ : P₂) (v w : P₁ × P₂ → MonoidAlgebra R (G₁ × G₂)) :
    tensorProj q₂ (v - w) = tensorProj q₂ v - tensorProj q₂ w := by
  funext p
  simp only [tensorProj, Pi.sub_apply, map_sub]

omit [DecidableEq P₁] [Fintype P₁] [Fintype P₂] in
private theorem tensorProj_tensorSect (q₂ : P₂) (f : P₁ → MonoidAlgebra R G₁) :
    tensorProj q₂ (tensorSect (G₂ := G₂) q₂ f) = f := by
  funext p
  simp only [tensorProj, tensorSect, ite_true, mapDomainRingHom_fst_mapDomainRingHom_inl]

omit [DecidableEq P₁] [Fintype P₁] [Fintype P₂] in
private theorem tensorSect_zero (q₂ : P₂) :
    tensorSect q₂ (0 : P₁ → MonoidAlgebra R G₁) = (0 : P₁ × P₂ → MonoidAlgebra R (G₁ × G₂)) := by
  funext x
  simp [tensorSect]

/-- The projection is a chain map onto the complex of `m₁`, when the entries of `m₂` into `q₂`
have augmentation zero. -/
private theorem tensorProj_twistedDifferential {q₂ : P₂}
    (hε₂ : ∀ q, augmentation R G₂ (m₂ q q₂) = 0) (v : P₁ × P₂ → MonoidAlgebra R (G₁ × G₂)) :
    tensorProj q₂
        (twistedDifferential (tensorGroupAlgebraMatrix ind₁ m₁ m₂)
          (trivialGrading R (MonoidAlgebra R (G₁ × G₂))) 0 v) =
      twistedDifferential m₁ (trivialGrading R (MonoidAlgebra R G₁)) 0 (tensorProj q₂ v) := by
  funext p
  simp only [tensorProj, twistedDifferential_trivialGrading_zero_apply,
    sum_mul_tensorGroupAlgebraMatrix, map_add, map_sum, map_mul,
    mapDomainRingHom_fst_mapDomainRingHom_inl, Units.smul_def, map_zsmul,
    mapDomainRingHom_fst_mapDomainRingHom_inr, hε₂, single_zero, mul_zero, Finset.sum_const_zero,
    smul_zero, add_zero]

/-- The section is a chain map from the complex of `m₁`, when `q₂` is a cycle of `m₂`. -/
private theorem twistedDifferential_tensorSect {q₂ : P₂} (hq₂ : ∀ q, m₂ q₂ q = 0)
    (f : P₁ → MonoidAlgebra R G₁) :
    twistedDifferential (tensorGroupAlgebraMatrix ind₁ m₁ m₂)
        (trivialGrading R (MonoidAlgebra R (G₁ × G₂))) 0 (tensorSect q₂ f) =
      tensorSect q₂ (twistedDifferential m₁ (trivialGrading R (MonoidAlgebra R G₁)) 0 f) := by
  funext x
  rw [twistedDifferential_trivialGrading_zero_apply, sum_mul_tensorGroupAlgebraMatrix]
  simp only [tensorSect, twistedDifferential_trivialGrading_zero_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hq₂, map_zero, mul_zero, smul_zero, add_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, ← map_mul, ← map_sum]

/-! ### Acyclicity away from the minimum -/

/-- **The inductive step.** Let `u` be a cycle of the tensor product with zero projection,
vanishing at every generator whose first index exceeds `k`. Then some `w` with zero projection,
vanishing off the first index `k`, has boundary equal to `u` at every generator of first index at
least `k`. -/
private theorem exists_twistedDifferential_eq_of_le
    (hdeg₁ : ∀ x y, ind₁ y + 1 ≠ ind₁ x → m₁ x y = 0) {q₂ : P₂} (hq₂ : ∀ q, m₂ q₂ q = 0)
    (hres₂ : ∀ v : P₂ → MonoidAlgebra R G₂,
      twistedDifferential m₂ (trivialGrading R (MonoidAlgebra R G₂)) 0 v = 0 →
        augmentation R G₂ (v q₂) = 0 →
          ∃ w, twistedDifferential m₂ (trivialGrading R (MonoidAlgebra R G₂)) 0 w = v)
    (k : ℤ) (u : P₁ × P₂ → MonoidAlgebra R (G₁ × G₂)) (hu : ∀ x, k < ind₁ x.1 → u x = 0)
    (hDu : twistedDifferential (tensorGroupAlgebraMatrix ind₁ m₁ m₂)
      (trivialGrading R (MonoidAlgebra R (G₁ × G₂))) 0 u = 0)
    (hπu : tensorProj q₂ u = 0) :
    ∃ w, (∀ x, ind₁ x.1 ≠ k → w x = 0) ∧ tensorProj q₂ w = 0 ∧
      ∀ x, k ≤ ind₁ x.1 → twistedDifferential (tensorGroupAlgebraMatrix ind₁ m₁ m₂)
        (trivialGrading R (MonoidAlgebra R (G₁ × G₂))) 0 w x = u x := by
  -- For a function vanishing above first index `k`, the terms of `m₁` vanish at first index at
  -- least `k`, since the entries of `m₁` lower the index by one.
  have hfirst (w : P₁ × P₂ → MonoidAlgebra R (G₁ × G₂)) (hw : ∀ x, k < ind₁ x.1 → w x = 0)
      (x : P₁ × P₂) (hx : k ≤ ind₁ x.1) :
      ∑ p, w (p, x.2) * mapDomainRingHom R (MonoidHom.inl G₁ G₂) (m₁ p x.1) = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hp : k < ind₁ p
    · rw [hw _ hp, zero_mul]
    · rw [hdeg₁ p x.1 (by omega), map_zero, mul_zero]
  -- So each row of `u` at first index `k` is a cycle of `m₂`, hence a boundary.
  have hW (p : P₁) : ∃ W : P₂ → MonoidAlgebra R (G₁ × G₂), ind₁ p = k →
      ∀ y, ∑ q, W q * mapDomainRingHom R (MonoidHom.inr G₁ G₂) (m₂ q y) = u (p, y) := by
    by_cases hp : ind₁ p = k
    · refine (exists_sum_mul_mapDomain_inr_eq m₂ hres₂ (fun q ↦ u (p, q)) (fun y ↦ ?_)
        (congrFun hπu p)).imp fun W hW _ ↦ hW
      have h := congrFun hDu (p, y)
      rw [twistedDifferential_trivialGrading_zero_apply, sum_mul_tensorGroupAlgebraMatrix,
        hfirst u hu (p, y) hp.ge, zero_add] at h
      exact (smul_eq_zero_iff_eq _).1 h
    · exact ⟨0, fun h ↦ absurd h hp⟩
  choose W hW using hW
  set w : P₁ × P₂ → MonoidAlgebra R (G₁ × G₂) :=
    fun x ↦ if ind₁ x.1 = k then (ind₁ x.1).negOnePow • W x.1 x.2 else 0
  have hw₀ (x : P₁ × P₂) (hx : ind₁ x.1 ≠ k) :
      w x - tensorSect (G₂ := G₂) q₂ (tensorProj q₂ w) x = 0 := by
    simp [w, tensorSect, tensorProj, hx]
  refine ⟨w - tensorSect q₂ (tensorProj q₂ w), hw₀,
    by rw [tensorProj_sub, tensorProj_tensorSect, sub_self], fun x hx ↦ ?_⟩
  rw [twistedDifferential_trivialGrading_zero_apply, sum_mul_tensorGroupAlgebraMatrix,
    hfirst (w - tensorSect q₂ (tensorProj q₂ w)) (fun x hx' ↦ hw₀ x (by omega)) x hx, zero_add]
  rcases hx.eq_or_lt with hx | hx
  · -- At first index `k`, the terms of `m₂` recover `u`.
    have hxk : ind₁ x.1 = k := hx.symm
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, w, tensorSect, hxk, ite_true,
      smul_mul_assoc, ← Finset.smul_sum, hW x.1 hxk, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, hq₂, map_zero, mul_zero, sub_zero, smul_smul, Int.units_mul_self,
      one_smul]
  · -- Above first index `k`, both sides vanish.
    rw [Finset.sum_eq_zero fun q _ ↦ by rw [Pi.sub_apply, hw₀ _ (by dsimp only; omega), zero_mul],
      smul_zero,
      hu x hx]

/-- A cycle of the tensor product with zero projection, vanishing above the first index
`k₀ + n`, where `k₀` is below every first index, is a boundary. -/
private theorem exists_twistedDifferential_eq_of_tensorProj_eq_zero
    (hdeg₁ : ∀ x y, ind₁ y + 1 ≠ ind₁ x → m₁ x y = 0) (hsq₁ : ∀ x y, ∑ z, m₁ x z * m₁ z y = 0)
    (hsq₂ : ∀ x y, ∑ z, m₂ x z * m₂ z y = 0) {q₂ : P₂} (hq₂ : ∀ q, m₂ q₂ q = 0)
    (hε₂ : ∀ q, augmentation R G₂ (m₂ q q₂) = 0)
    (hres₂ : ∀ v : P₂ → MonoidAlgebra R G₂,
      twistedDifferential m₂ (trivialGrading R (MonoidAlgebra R G₂)) 0 v = 0 →
        augmentation R G₂ (v q₂) = 0 →
          ∃ w, twistedDifferential m₂ (trivialGrading R (MonoidAlgebra R G₂)) 0 w = v)
    (k₀ : ℤ) (hk₀ : ∀ p, k₀ < ind₁ p) (n : ℕ) (u : P₁ × P₂ → MonoidAlgebra R (G₁ × G₂))
    (hu : ∀ x, k₀ + n < ind₁ x.1 → u x = 0)
    (hDu : twistedDifferential (tensorGroupAlgebraMatrix ind₁ m₁ m₂)
      (trivialGrading R (MonoidAlgebra R (G₁ × G₂))) 0 u = 0)
    (hπu : tensorProj q₂ u = 0) :
    ∃ w, twistedDifferential (tensorGroupAlgebraMatrix ind₁ m₁ m₂)
      (trivialGrading R (MonoidAlgebra R (G₁ × G₂))) 0 w = u := by
  induction n generalizing u with
  | zero =>
    have hu₀ : u = 0 := funext fun x ↦ hu x (by simpa using hk₀ x.1)
    exact ⟨0, by rw [hu₀, map_zero]⟩
  | succ n ih =>
    obtain ⟨w, -, hwπ, hwD⟩ := exists_twistedDifferential_eq_of_le ind₁ m₁ m₂ hdeg₁ hq₂ hres₂
      (k₀ + (n + 1 : ℕ)) u hu hDu hπu
    obtain ⟨w', hw'⟩ := ih (u - twistedDifferential (tensorGroupAlgebraMatrix ind₁ m₁ m₂)
        (trivialGrading R (MonoidAlgebra R (G₁ × G₂))) 0 w)
      (fun x hx ↦ by rw [Pi.sub_apply, hwD x (by push_cast; omega), sub_self])
      (by rw [map_sub, hDu, twistedDifferential_twistedDifferential_trivialGrading_zero
        (sum_tensorGroupAlgebraMatrix_mul_tensorGroupAlgebraMatrix ind₁ m₁ m₂ hdeg₁ hsq₁ hsq₂),
        sub_self])
      (by rw [tensorProj_sub, hπu, tensorProj_twistedDifferential ind₁ m₁ m₂ hε₂, hwπ, map_zero,
        sub_self])
    exact ⟨w' + w, by rw [map_add, hw', sub_add_cancel]⟩

/-- **Acyclicity away from the minimum passes to tensor products over group algebras.** Let `m₁`
and `m₂` be matrices over `R[G₁]` and `R[G₂]` which square to zero, the entries of `m₁` joining
generators whose indices differ by one. Suppose that the twisted complexes of `m₁` and `m₂` are
acyclic away from `q₁` and `q₂`: every cycle whose coefficient at `q₁`, respectively `q₂`, has
augmentation zero is a boundary. Suppose moreover that `q₂` is a cycle, `m₂ q₂ q = 0`, as for a
generator of least index, and that the entries of `m₂` into `q₂` have augmentation zero. Then every
cycle of the twisted complex of the tensor product over `R[G₁ × G₂]` whose coefficient at
`(q₁, q₂)` has augmentation zero is a boundary. -/
theorem exists_twistedDifferential_tensorGroupAlgebraMatrix_eq
    (hdeg₁ : ∀ x y, ind₁ y + 1 ≠ ind₁ x → m₁ x y = 0) (hsq₁ : ∀ x y, ∑ z, m₁ x z * m₁ z y = 0)
    (hsq₂ : ∀ x y, ∑ z, m₂ x z * m₂ z y = 0) {q₁ : P₁} {q₂ : P₂} (hq₂ : ∀ q, m₂ q₂ q = 0)
    (hε₂ : ∀ q, augmentation R G₂ (m₂ q q₂) = 0)
    (hres₁ : ∀ v : P₁ → MonoidAlgebra R G₁,
      twistedDifferential m₁ (trivialGrading R (MonoidAlgebra R G₁)) 0 v = 0 →
        augmentation R G₁ (v q₁) = 0 →
          ∃ w, twistedDifferential m₁ (trivialGrading R (MonoidAlgebra R G₁)) 0 w = v)
    (hres₂ : ∀ v : P₂ → MonoidAlgebra R G₂,
      twistedDifferential m₂ (trivialGrading R (MonoidAlgebra R G₂)) 0 v = 0 →
        augmentation R G₂ (v q₂) = 0 →
          ∃ w, twistedDifferential m₂ (trivialGrading R (MonoidAlgebra R G₂)) 0 w = v)
    (v : P₁ × P₂ → MonoidAlgebra R (G₁ × G₂))
    (hv : twistedDifferential (tensorGroupAlgebraMatrix ind₁ m₁ m₂)
      (trivialGrading R (MonoidAlgebra R (G₁ × G₂))) 0 v = 0)
    (hvq : augmentation R (G₁ × G₂) (v (q₁, q₂)) = 0) :
    ∃ w, twistedDifferential (tensorGroupAlgebraMatrix ind₁ m₁ m₂)
      (trivialGrading R (MonoidAlgebra R (G₁ × G₂))) 0 w = v := by
  -- The projection of `v` is a cycle of `m₁` whose coefficient at `q₁` has augmentation zero,
  -- hence the boundary of some `g`.
  obtain ⟨g, hg⟩ := hres₁ (tensorProj q₂ v)
    (by rw [← tensorProj_twistedDifferential ind₁ m₁ m₂ hε₂, hv]; funext p; simp [tensorProj])
    (by rw [tensorProj, ← RingHom.comp_apply, augmentation_comp_mapDomainRingHom, hvq])
  -- Bounds below and above for the first index.
  have hbound (p : P₁) : |ind₁ p| ≤ ∑ p, |ind₁ p| :=
    Finset.single_le_sum (f := fun p ↦ |ind₁ p|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p)
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, ∀ p, k₀ < ind₁ p :=
    ⟨-(∑ p, |ind₁ p|) - 1, fun p ↦ by linarith [hbound p, neg_abs_le (ind₁ p)]⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ p, ind₁ p ≤ k₀ + n :=
    ⟨(∑ p, |ind₁ p| - k₀).toNat, fun p ↦ by
      linarith [hbound p, le_abs_self (ind₁ p), Int.self_le_toNat (∑ p, |ind₁ p| - k₀)]⟩
  -- `v` minus the section of its projection is a cycle with zero projection, hence a boundary.
  obtain ⟨w, hw⟩ := exists_twistedDifferential_eq_of_tensorProj_eq_zero ind₁ m₁ m₂ hdeg₁ hsq₁
    hsq₂ hq₂ hε₂ hres₂ k₀ hk₀ n (v - tensorSect q₂ (tensorProj q₂ v))
    (fun x hx ↦ absurd hx (not_lt.2 (hn x.1)))
    (by rw [map_sub, hv, twistedDifferential_tensorSect ind₁ m₁ m₂ hq₂, ← hg,
      twistedDifferential_twistedDifferential_trivialGrading_zero hsq₁, tensorSect_zero, sub_zero])
    (by rw [tensorProj_sub, tensorProj_tensorSect, sub_self])
  refine ⟨w + tensorSect q₂ g, ?_⟩
  rw [map_add, hw, twistedDifferential_tensorSect ind₁ m₁ m₂ hq₂, hg, sub_add_cancel]

/-! ### The contraction of the second factor -/

/-- **The twisted complex of the tensor product is the Koszul tensor product.** Under
`MonoidAlgebra.piTensorEquiv`, the twisted differential of `TauCeti.tensorGroupAlgebraMatrix` is
the Koszul differential `D₁ ⊗ 1 + τ ⊗ D₂`, where `τ` is the Koszul twist of the grading of
`P₁ → R[G₁]` with the generator `p` in degree `-ind₁ p`. -/
theorem twistedDifferential_tensorGroupAlgebraMatrix_piTensorEquiv
    (z : (P₁ → MonoidAlgebra R G₁) ⊗[R] (P₂ → MonoidAlgebra R G₂)) :
    twistedDifferential (tensorGroupAlgebraMatrix ind₁ m₁ m₂) (trivialGrading R _) 0
        (piTensorEquiv R G₁ G₂ P₁ P₂ z) =
      piTensorEquiv R G₁ G₂ P₁ P₂
        (((twistedDifferential m₁ (trivialGrading R _) 0).rTensor _ +
          TensorProduct.map ((InternalGrading.ofDecomposition
              (twistedTotalGrading (trivialGrading R (MonoidAlgebra R G₁)) ind₁)).koszulTwist 1)
            (twistedDifferential m₂ (trivialGrading R _) 0) :
          _ →ₗ[R] (P₁ → MonoidAlgebra R G₁) ⊗[R] (P₂ → MonoidAlgebra R G₂)) z) := by
  suffices h : (piTensorEquiv R G₁ G₂ P₁ P₂).toLinearMap ∘ₗ
      ((twistedDifferential m₁ (trivialGrading R _) 0).rTensor _ +
        TensorProduct.map ((InternalGrading.ofDecomposition
            (twistedTotalGrading (trivialGrading R (MonoidAlgebra R G₁)) ind₁)).koszulTwist 1)
          (twistedDifferential m₂ (trivialGrading R _) 0)) =
      twistedDifferential (tensorGroupAlgebraMatrix ind₁ m₁ m₂) (trivialGrading R _) 0 ∘ₗ
        (piTensorEquiv R G₁ G₂ P₁ P₂).toLinearMap from (LinearMap.congr_fun h z).symm
  refine TensorProduct.ext' fun v w ↦ funext fun ⟨x', y'⟩ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.rTensor_tmul, map_tmul,
    map_add, Pi.add_apply, LinearEquiv.coe_toLinearMap, piTensorEquiv_tmul,
    twistedDifferential_trivialGrading_zero_apply,
    koszulTwist_twistedTotalGrading_trivialGrading_apply,
    Fintype.sum_prod_type, tensorGroupAlgebraMatrix_apply, mul_add, Finset.sum_add_distrib,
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

variable {ind₁ m₁ m₂} in
/-- **Acyclicity away from the minimum passes to the Koszul tensor product, for a second factor
with a minimal generator.** Let `m₁` be a matrix over `R[G₁]` on `P₁`, with entries only from a
generator to one of index one less, whose twisted complex is acyclic away from `q₁`: every cycle
whose coefficient at `q₁` has augmentation zero is a boundary. Let `m₂` be a matrix over `R[G₂]` on
`P₂` graded by `ind₂`, with entries only from a generator to one of index one less and squaring to
zero, `q₂` a generator of minimal index, into which every entry `m₂ q q₂` has augmentation zero, and
suppose that its twisted complex is acyclic away from `q₂`. Then the twisted complex of the tensor
product (`TauCeti.tensorGroupAlgebraMatrix`) over `R[G₁ × G₂]` is acyclic away from `(q₁, q₂)`.
Unlike `TauCeti.exists_twistedDifferential_tensorGroupAlgebraMatrix_eq`, `m₁` need not square to
zero. -/
theorem exists_twistedDifferential_tensorGroupAlgebraMatrix_eq_of_forall_le {ind₂ : P₂ → ℤ}
    (hdeg₁ : ∀ x y, ind₁ y + 1 ≠ ind₁ x → m₁ x y = 0) {q₁ : P₁}
    (hres₁ : ∀ v : P₁ → MonoidAlgebra R G₁,
      twistedDifferential m₁ (trivialGrading R (MonoidAlgebra R G₁)) 0 v = 0 →
        augmentation R G₁ (v q₁) = 0 →
          ∃ w, twistedDifferential m₁ (trivialGrading R (MonoidAlgebra R G₁)) 0 w = v)
    (hdeg₂ : ∀ x y, ind₂ y + 1 ≠ ind₂ x → m₂ x y = 0) (hsq₂ : ∀ x y, ∑ z, m₂ x z * m₂ z y = 0)
    {q₂ : P₂} (hq₂ : ∀ q, ind₂ q₂ ≤ ind₂ q) (hε₂ : ∀ q, augmentation R G₂ (m₂ q q₂) = 0)
    (hres₂ : ∀ v : P₂ → MonoidAlgebra R G₂,
      twistedDifferential m₂ (trivialGrading R (MonoidAlgebra R G₂)) 0 v = 0 →
        augmentation R G₂ (v q₂) = 0 →
          ∃ w, twistedDifferential m₂ (trivialGrading R (MonoidAlgebra R G₂)) 0 w = v)
    (v : P₁ × P₂ → MonoidAlgebra R (G₁ × G₂))
    (hv : twistedDifferential (tensorGroupAlgebraMatrix ind₁ m₁ m₂) (trivialGrading R _) 0 v = 0)
    (hvq : augmentation R (G₁ × G₂) (v (q₁, q₂)) = 0) :
    ∃ w, twistedDifferential (tensorGroupAlgebraMatrix ind₁ m₁ m₂) (trivialGrading R _) 0 w =
      v := by
  set Da := twistedDifferential m₁ (trivialGrading R (MonoidAlgebra R G₁)) 0
  set Db := twistedDifferential m₂ (trivialGrading R (MonoidAlgebra R G₂)) 0
  -- The contraction of the second factor onto `R`, from the augmentation as an algebra map.
  set ε : MonoidAlgebra R G₂ →ₐ[R] R := lift R R G₂ 1
  have hε : ∀ p, ε p = augmentation R G₂ p := fun p ↦ by simp [ε, lift_one_apply]
  obtain ⟨h, hh, -⟩ := exists_twistedDifferential_homotopy_of_acyclic ε hdeg₂ hsq₂ hq₂
    (by simpa [hε] using hε₂) (by simpa [hε] using hres₂)
  let c : LinearContraction Db (0 : Module.End R R) :=
    { incl := LinearMap.toSpanSingleton R _ (Pi.single q₂ 1)
      proj := augmentationLinearMap R G₂ ∘ₗ LinearMap.proj q₂
      homotopy := h
      dM_comp_incl := LinearMap.ext_ring <| by
        simpa [Db] using twistedDifferential_trivialGrading_single_one_of_forall_le hdeg₂ hq₂
      proj_comp_dM := LinearMap.ext fun w ↦ by simp [Db, hε₂]
      proj_comp_incl := LinearMap.ext_ring (by simp)
      dM_comp_homotopy_add_homotopy_comp_dM := LinearMap.ext fun w ↦ by simpa [hε] using hh w }
  -- Tensored with the first factor, it contracts the tensor product onto `(P₁ → R[G₁]) ⊗ R`.
  set c' := c.lTensor (isHomogeneous_twistedDifferential_trivialGrading (R := R) hdeg₁)
  set e := piTensorEquiv R G₁ G₂ P₁ P₂
  have hrid : ∀ y, TensorProduct.rid R _
      ((Da.rTensor R + TensorProduct.map ((InternalGrading.ofDecomposition
          (twistedTotalGrading (trivialGrading R (MonoidAlgebra R G₁)) ind₁)).koszulTwist 1) 0 :
        (P₁ → MonoidAlgebra R G₁) ⊗[R] R →ₗ[R] (P₁ → MonoidAlgebra R G₁) ⊗[R] R) y) =
      Da (TensorProduct.rid R _ y) := by
    have : (TensorProduct.rid R (P₁ → MonoidAlgebra R G₁)).toLinearMap ∘ₗ
        (Da.rTensor R + TensorProduct.map ((InternalGrading.ofDecomposition
          (twistedTotalGrading (trivialGrading R (MonoidAlgebra R G₁)) ind₁)).koszulTwist 1) 0) =
        Da ∘ₗ (TensorProduct.rid R (P₁ → MonoidAlgebra R G₁)).toLinearMap :=
      TensorProduct.ext' fun u r ↦ by simp
    exact LinearMap.congr_fun this
  have hx : (Da.rTensor _ + TensorProduct.map ((InternalGrading.ofDecomposition
      (twistedTotalGrading (trivialGrading R (MonoidAlgebra R G₁)) ind₁)).koszulTwist 1) Db :
      (P₁ → MonoidAlgebra R G₁) ⊗[R] (P₂ → MonoidAlgebra R G₂) →ₗ[R]
        (P₁ → MonoidAlgebra R G₁) ⊗[R] (P₂ → MonoidAlgebra R G₂)) (e.symm v) = 0 :=
    e.injective (by
      rw [← twistedDifferential_tensorGroupAlgebraMatrix_piTensorEquiv,
        LinearEquiv.apply_symm_apply, hv, map_zero])
  -- The projection of `e⁻¹ v` is, through `rid`, a cycle of `m₁` of augmentation zero at `q₁`.
  obtain ⟨w, hw⟩ := hres₁ (TensorProduct.rid R _ (c'.proj (e.symm v)))
    (by rw [← hrid, ← c'.proj_dM_apply, hx, map_zero, map_zero])
    (by
      rw [← hvq, ← LinearEquiv.apply_symm_apply e v, augmentation_piTensorEquiv_apply,
        LinearEquiv.apply_symm_apply]
      simp only [c', c, LinearContraction.lTensor_proj])
  obtain ⟨z', hz'⟩ := c'.exists_dM_eq_of_proj_eq_dN hx (y := (TensorProduct.rid R _).symm w)
    ((TensorProduct.rid R _).injective (by rw [hrid, LinearEquiv.apply_symm_apply, hw]))
  exact ⟨e z', by
    rw [twistedDifferential_tensorGroupAlgebraMatrix_piTensorEquiv, hz',
      LinearEquiv.apply_symm_apply]⟩

end TauCeti
