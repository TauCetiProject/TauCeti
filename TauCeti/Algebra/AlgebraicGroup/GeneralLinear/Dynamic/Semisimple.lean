/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Torus
public import TauCeti.RepresentationTheory.OfGL
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Conjugacy
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.Submodule
import TauCeti.LinearAlgebra.Basis.Triangular
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Semisimple representations and the dynamic parabolic subgroups of `GL_n`

Let `k` be a field. Each cocharacter `λ` of `GL_n` over `k` is conjugate, by a rational point, to a
weight cocharacter (`BialgHom.exists_eq_conjCocharacter_weightCocharacter`). So the dynamic
parabolic `P(λ)` is the stabilizer of a filtration of `k ^ n`, and its Levi subgroups `Z(pλp⁻¹)`,
for `p` in `P(λ)`, are the stabilizers of the gradings that induce the same weight filtration.

It follows that a homomorphism `ρ : G → GL_n(k)` is a semisimple representation exactly when it is
completely reducible in the sense of Serre: if `P(λ)` contains the image of `ρ`, then a Levi
subgroup `Z(pλp⁻¹)` of `P(λ)` contains it. The field is arbitrary, and `G` is an abstract monoid.

For the first direction, the image preserves a filtration. Semisimplicity gives an equivariant
projection that kills each step. The projections of the basis vectors are a second basis, for which
the representation is graded. For the other direction, a stable subspace is one step of a
filtration with weights `0` and `1`, and a grading that induces it gives a stable complement.

## Main results

* `MonoidHom.isSemisimpleRepresentation_ofGL_iff_exists_levi`: the criterion for semisimplicity.

## References

* J.-P. Serre, *Complète réductibilité*, Séminaire Bourbaki 932 (2003-2004), §3.2.2.
* [G. Böckle, M. Harris, C. Khare, J. Thorne, *`Ĝ`-local systems on smooth projective curves are
  potentially automorphic*, §3.1](https://arxiv.org/abs/1609.03491)
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  §VIII.3.1](https://arxiv.org/abs/2102.13459)
-/

public section

open WithConv BialgHom TauCeti.Cocharacter Matrix.GeneralLinearGroup Submodule

namespace TauCeti.GeneralLinear

universe u

section Basis

variable {k G V ι : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

/-- For a stable subspace `W` of a semisimple representation, there is an equivariant projection
with kernel `W`. -/
private theorem exists_equivariant_projection (ρ : Representation k G V)
    (hρ : ρ.IsSemisimpleRepresentation) (W : Submodule k V) (hW : ∀ g, W.map (ρ g) ≤ W) :
    ∃ q : V →ₗ[k] V, (∀ g v, q (ρ g v) = ρ g (q v)) ∧ (∀ v ∈ W, q v = 0) ∧
      ∀ v, v - q v ∈ W := by
  let W' : Subrepresentation ρ := ⟨W, fun g _ hv ↦ hW g (mem_map_of_mem hv)⟩
  obtain ⟨C, hC⟩ := hρ.exists_isCompl W'
  have hC' : IsCompl C.toSubmodule W := Subrepresentation.isCompl_toSubmodule.2 hC.symm
  refine ⟨C.toSubmodule.subtype ∘ₗ C.toSubmodule.projectionOnto W hC', fun g v ↦ ?_,
    fun v hv ↦ ?_, fun v ↦ ?_⟩
  · have h := (Subrepresentation.isIntertwiningMap_projectionOnto hC.symm).isIntertwining g v
    exact (congrArg Subtype.val h).trans (C.coe_toRepresentation_apply g _)
  · rw [LinearMap.comp_apply, (projectionOnto_apply_eq_zero_iff hC').2 hv, map_zero]
  · rw [← projectionOnto_apply_eq_zero_iff hC', map_sub, LinearMap.comp_apply, subtype_apply,
      projectionOnto_apply_left, sub_self]

/-- A semisimple representation that preserves the weight filtration of a basis is graded for a
second basis, which agrees with the first basis on the associated graded space. -/
private theorem exists_graded_basis [Finite ι] (b : Module.Basis ι k V)
    (w : ι → ℤ) (ρ : Representation k G V) (hρ : ρ.IsSemisimpleRepresentation)
    (h : ∀ g i j, w i < w j → b.repr (ρ g (b j)) i = 0) :
    ∃ b' : Module.Basis ι k V, (∀ i j, w i < w j → b.repr (b' j) i = 0) ∧
      ∀ g i j, w i ≠ w j → b'.repr (ρ g (b' j)) i = 0 := by
  classical
  have := Fintype.ofFinite ι
  -- `q m` is an equivariant projection that kills the basis vectors of weight above `m`.
  choose q hq hq0 hqs using fun m : ℤ ↦
    exists_equivariant_projection ρ hρ (span k (b '' {i | m < w i})) fun g ↦
      (b.map_span_image_le_iff (ρ g)).2 fun j hj i hi ↦ h g i j ((not_lt.1 hi).trans_lt hj)
  have hdet : b.det (fun j ↦ q (w j) (b j)) = 1 := by
    rw [b.det_eq_prod_of_sub_smul_mem_span_image_apply_lt (fun i ↦ -w i) (c := 1) fun j ↦ ?_]
    · simp
    · simpa using neg_mem (hqs (w j) (b j))
  obtain ⟨hli, hsp⟩ := b.is_basis_iff_det.2 (hdet ▸ isUnit_one)
  let b' := Module.Basis.mk hli hsp.ge
  have hb' (j : ι) : b' j = q (w j) (b j) := Module.Basis.mk_apply hli hsp.ge j
  refine ⟨b', fun i j hij ↦ ?_, fun g i j hij ↦ ?_⟩
  · have h1 := b.mem_span_image_iff_repr_eq_zero.1 (hqs (w j) (b j)) i hij.not_gt
    have hne : i ≠ j := fun h2 ↦ hij.ne (congrArg w h2)
    rw [map_sub, _root_.sub_apply, b.repr_self, Finsupp.single_eq_of_ne hne, zero_sub,
      neg_eq_zero] at h1
    rw [hb', h1]
  · suffices hmem : ρ g (b' j) ∈ span k (b' '' {l | w l = w j}) from
      b'.mem_span_image_iff_repr_eq_zero.1 hmem i hij
    rw [hb', ← hq, ← b.sum_repr (ρ g (b j)), map_sum]
    refine sum_mem fun l _ ↦ ?_
    rw [map_smul]
    rcases lt_trichotomy (w l) (w j) with hl | hl | hl
    · rw [h g l j hl, zero_smul]
      exact zero_mem _
    · have hl' : q (w j) (b l) = b' l := by rw [hb', hl]
      rw [hl']
      exact smul_mem _ _ (subset_span ⟨l, hl, rfl⟩)
    · rw [hq0 (w j) (b l) (subset_span ⟨l, hl, rfl⟩), smul_zero]
      exact zero_mem _

/-- Let `W` be a stable subspace that some vectors of the basis `b` span. If `ρ` is graded for a
basis `b'` that induces the same subspace, then `W` has a stable complement. -/
private theorem exists_isCompl_of_basis (b b' : Module.Basis ι k V) (s : Set ι)
    (ρ : Representation k G V) (W : Subrepresentation ρ)
    (hW : W.toSubmodule = span k (b '' s)) (h1 : ∀ j ∈ s, ∀ i ∉ s, b.repr (b' j) i = 0)
    (h2 : ∀ j ∈ s, ∀ i ∉ s, b'.repr (b j) i = 0)
    (h : ∀ g, ∀ j ∉ s, ∀ i ∈ s, b'.repr (ρ g (b' j)) i = 0) : ∃ C, IsCompl W C := by
  have hW' : W.toSubmodule = span k (b' '' s) := by
    refine hW.trans (le_antisymm ?_ ?_)
    · simpa using (b'.map_span_image_le_iff LinearMap.id).2 h2
    · simpa using (b.map_span_image_le_iff LinearMap.id).2 h1
  let C : Subrepresentation ρ := ⟨span k (b' '' sᶜ), fun g _ hv ↦
    (b'.map_span_image_le_iff (ρ g)).2 (fun j hj i hi ↦ h g j hj i (Set.notMem_compl_iff.1 hi))
      (mem_map_of_mem hv)⟩
  refine ⟨C, Subrepresentation.isCompl_toSubmodule.1 ?_⟩
  rw [hW']
  exact b'.linearIndependent.isCompl_span_image b'.span_eq isCompl_compl

end Basis

/-! ### The criterion -/

section Criterion

variable {k : Type u} {G : Type*} [Field k] [Monoid G] {n : ℕ}

private theorem mem_parabolic_iff_columnBasis (w : Fin n → ℤ) (P A : GL (Fin n) k) :
    (pointsMulEquiv n).symm A ∈
        parabolic k ((weightCocharacter (R := k) w).conjCocharacter ((pointsMulEquiv n).symm P)) ↔
      ∀ i j, w i < w j →
        (columnBasis P).repr (A.val.mulVec (columnBasis P j)) i = 0 := by
  simp only [Dynamic.mem_parabolic_conjCocharacter_weightCocharacter_iff, columnBasis_repr_mulVec,
    MulEquiv.apply_symm_apply, Algebra.algebraMap_self, Matrix.GeneralLinearGroup.map_id,
    MonoidHom.id_apply, Matrix.BlockTriangular, Function.comp_apply, OrderDual.toDual_lt_toDual]

private theorem mem_levi_iff_columnBasis (w : Fin n → ℤ) (P A : GL (Fin n) k) :
    (pointsMulEquiv n).symm A ∈
        levi k ((weightCocharacter (R := k) w).conjCocharacter ((pointsMulEquiv n).symm P)) ↔
      ∀ i j, w i ≠ w j →
        (columnBasis P).repr (A.val.mulVec (columnBasis P j)) i = 0 := by
  simp only [Dynamic.mem_levi_conjCocharacter_weightCocharacter_iff, columnBasis_repr_mulVec,
    MulEquiv.apply_symm_apply, Algebra.algebraMap_self, Matrix.GeneralLinearGroup.map_id,
    MonoidHom.id_apply]

/-- The matrix `Q` takes the columns of `P` to the columns of `Q * P`. -/
private theorem columnBasis_mul_apply (P Q : GL (Fin n) k) (j : Fin n) :
    columnBasis (Q * P) j = Q.val.mulVec (columnBasis P j) := by
  simp only [columnBasis_apply, ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, Units.val_mul]

/-- **Semisimple representations are the completely reducible homomorphisms.** A homomorphism
`ρ : G → GL_n(k)` is a semisimple representation exactly when, for each cocharacter `λ` of `GL_n`
such that `P(λ)` contains the image of `ρ`, some Levi subgroup `Z(pλp⁻¹)` of `P(λ)` contains it. -/
theorem _root_.MonoidHom.isSemisimpleRepresentation_ofGL_iff_exists_levi (ρ : G →* GL (Fin n) k) :
    (Representation.ofGL ρ).IsSemisimpleRepresentation ↔
      ∀ l : coordinateHopfAlgebra k n →ₐc[k] LaurentPolynomial k,
        (∀ g, (pointsMulEquiv n).symm (ρ g) ∈ parabolic k l) →
          ∃ p ∈ parabolic k l, ∀ g,
            (pointsMulEquiv n).symm (ρ g) ∈ levi k (l.conjCocharacter p) := by
  have hσ (g : G) (v : Fin n → k) : Representation.ofGL ρ g v = (ρ g).val.mulVec v := by
    rw [Representation.ofGL_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  constructor
  · intro hs l hl
    obtain ⟨g, w, rfl⟩ := l.exists_eq_conjCocharacter_weightCocharacter
    obtain ⟨P, rfl⟩ := (pointsMulEquiv (R := k) (A := k) n).symm.surjective g
    obtain ⟨b', h1, h2⟩ := exists_graded_basis (columnBasis P) w _ hs fun g i j hij ↦ by
      rw [hσ]
      exact (mem_parabolic_iff_columnBasis w P _).1 (hl g) i j hij
    obtain ⟨Q, rfl⟩ := columnBasis_surjective b'
    have hQ : Q * P⁻¹ * P = Q := inv_mul_cancel_right Q P
    refine ⟨(pointsMulEquiv n).symm (Q * P⁻¹), (mem_parabolic_iff_columnBasis w P _).2
      fun i j hij ↦ ?_, fun g ↦ ?_⟩
    · rw [← columnBasis_mul_apply, hQ]
      exact h1 i j hij
    · rw [conjCocharacter_conjCocharacter, ← map_mul, hQ, mem_levi_iff_columnBasis]
      exact fun i j hij ↦ hσ g _ ▸ h2 g i j hij
  · refine fun h ↦ ⟨fun W ↦ ?_⟩
    obtain ⟨b, s, hs, -⟩ :=
      W.toSubmodule.exists_basis_mem_iff_forall_repr_eq_zero (ι := Fin n) (by simp)
    obtain ⟨P, rfl⟩ := columnBasis_surjective b
    have hW : W.toSubmodule = span k (columnBasis P '' s) := Submodule.ext fun v ↦
      (hs v).trans (columnBasis P).mem_span_image_iff_repr_eq_zero.symm
    -- The basis vectors in `W` have weight `1`, and the other ones have weight `0`.
    let w (i : Fin n) : ℤ := if i ∈ s then 1 else 0
    have hw (i j : Fin n) : w i < w j ↔ j ∈ s ∧ i ∉ s := by
      by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [w, hi, hj]
    obtain ⟨p, hp, hlevi⟩ := h ((weightCocharacter (R := k) w).conjCocharacter
      ((pointsMulEquiv n).symm P)) fun g ↦ (mem_parabolic_iff_columnBasis w P _).2 fun i j hij ↦ by
        obtain ⟨hj, hi⟩ := (hw i j).1 hij
        have hmem : columnBasis P j ∈ W.toSubmodule := hW ▸ subset_span ⟨j, hj, rfl⟩
        exact hσ g _ ▸ (hs _).1 (W.apply_mem_toSubmodule g hmem) i hi
    obtain ⟨Q, rfl⟩ := (pointsMulEquiv (R := k) (A := k) n).symm.surjective p
    have hQ := (mem_parabolic_iff_columnBasis w P _).1 hp
    have hQ' := (mem_parabolic_iff_columnBasis w P Q⁻¹).1 (by rw [map_inv]; exact inv_mem hp)
    refine exists_isCompl_of_basis (columnBasis P) (columnBasis (Q * P)) s _ W hW
      (fun j hj i hi ↦ ?_) (fun j hj i hi ↦ ?_) fun g j hj i hi ↦ ?_
    · rw [columnBasis_mul_apply]
      exact hQ i j ((hw i j).2 ⟨hj, hi⟩)
    · rw [columnBasis_repr_columnBasis, mul_inv_rev, ← columnBasis_repr_mulVec]
      exact hQ' i j ((hw i j).2 ⟨hj, hi⟩)
    · have h1 := hlevi g
      rw [conjCocharacter_conjCocharacter, ← map_mul, mem_levi_iff_columnBasis] at h1
      rw [hσ]
      exact h1 i j ((hw j i).2 ⟨hi, hj⟩).ne'

end Criterion

end TauCeti.GeneralLinear
