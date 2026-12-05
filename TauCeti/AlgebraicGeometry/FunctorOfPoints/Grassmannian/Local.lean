/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import TauCeti.RingTheory.Grassmannian.Basic
public import TauCeti.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.LinearAlgebra.Matrix.MaximalMinor
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The Grassmannian over a local ring

Over a local ring `A`, every finite projective module is free, so a point of the Grassmannian
`G(k, Aⁿ; A)` of rank-`k` quotients of `Aⁿ` is the kernel of a surjection `Aⁿ → Aᵏ`, that is, of a
`k × n` matrix `P` with `P *ᵥ -` surjective. Two such matrices have the same kernel exactly when
they differ by an element of `GL_k(A)` acting on the left, and `P *ᵥ -` is surjective exactly when
some maximal minor of `P` is a unit. This gives the classical description of `G(k, Aⁿ; A)` as the
`k × n` matrices with a unit `k × k` minor, modulo `GL_k(A)`.

## Main definitions

* `Module.Grassmannian.ofMatrix`: the point of `G(k, Aⁿ; A)` cut out by a `k × n` matrix with
  surjective `mulVec`, over any commutative ring `A`.
* `Module.Grassmannian.unitMinorSetoid`: `k × n` matrices with a unit maximal minor, up to
  `GL_k(A)` acting on the left.
* `Module.Grassmannian.localEquiv`: for a local ring `A`, `G(k, Aⁿ; A)` is in bijection with the
  quotient of `unitMinorSetoid`.
* `Module.Grassmannian.functorObjLocalEquiv`: the same for the value `G(k, A ⊗[R] Rⁿ; A)` of the
  Grassmannian functor of `Rⁿ` at a local `R`-algebra `A`.

## Main results

* `Module.Grassmannian.ofMatrix_eq_ofMatrix_iff`: two surjective matrices define the same point
  exactly when they differ by an element of `GL_k(A)` on the left.
* `Module.Grassmannian.exists_ofMatrix_eq`: over a local ring every point is cut out by a matrix.
* `Matrix.mulVec_surjective_iff_exists_isUnit_det_submatrix`: over a local ring, `P *ᵥ -` is
  surjective exactly when some maximal minor of `P` is a unit.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7.
* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R).
-/

public section

universe u

open TensorProduct

namespace Matrix

variable {A : Type*} [CommRing A] [IsLocalRing A] {m n : Type*} [Fintype m] [DecidableEq m]
  [Fintype n]

/-- **Surjective matrices over a local ring.** Over a local ring, `P *ᵥ -` is surjective exactly
when some maximal minor of `P` is a unit. The forward direction reduces to the residue field, where
a surjective matrix has independent rows and hence a nonzero maximal minor. -/
theorem mulVec_surjective_iff_exists_isUnit_det_submatrix {P : Matrix m n A} :
    Function.Surjective P.mulVec ↔ ∃ e : m ↪ n, IsUnit (P.submatrix id e).det := by
  refine ⟨fun hP ↦ ?_, fun ⟨e, he⟩ ↦ P.mulVec_surjective_of_isUnit_det_submatrix e.injective he⟩
  set f := IsLocalRing.residue A
  -- the reduction of `P` to the residue field is still surjective
  have hP' : Function.Surjective (P.map f).mulVec := fun u ↦ by
    obtain ⟨v, hv⟩ := hP fun i ↦ (IsLocalRing.residue_surjective (u i)).choose
    refine ⟨fun j ↦ f (v j), funext fun i ↦ ?_⟩
    have := congrArg f (congrFun hv i)
    rw [(IsLocalRing.residue_surjective (u i)).choose_spec] at this
    simpa [mulVec, dotProduct, map_sum, map_mul] using this
  obtain ⟨e, he⟩ := linearIndependent_row_iff_exists_det_submatrix_ne_zero.1
    (mulVec_surjective_iff_linearIndependent_row.1 hP')
  refine ⟨e, (IsLocalRing.residue_ne_zero_iff_isUnit _).1 ?_⟩
  rwa [RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map]

end Matrix

namespace Module.Grassmannian

variable {A : Type u} [CommRing A] {k n : ℕ}

/-- The point of `G(k, Aⁿ; A)` cut out by a `k × n` matrix `P` with `P *ᵥ -` surjective: the kernel
of `P *ᵥ - : Aⁿ → Aᵏ`. -/
noncomputable def ofMatrix (P : Matrix (Fin k) (Fin n) A) (hP : Function.Surjective P.mulVec) :
    G(k, Fin n → A; A) :=
  ofSurjective P.mulVecLin hP (rankAtStalk_fin_fun k)

@[simp]
theorem toSubmodule_ofMatrix (P : Matrix (Fin k) (Fin n) A) (hP : Function.Surjective P.mulVec) :
    (ofMatrix P hP).toSubmodule = LinearMap.ker P.mulVecLin :=
  toSubmodule_ofSurjective _ _ _

/-- **Matrices defining the same point.** Two `k × n` matrices with surjective `mulVec` cut out the
same point of `G(k, Aⁿ; A)` exactly when they differ by an element of `GL_k(A)` acting on the left:
two surjections with the same kernel differ by an automorphism of the target. -/
theorem ofMatrix_eq_ofMatrix_iff {P Q : Matrix (Fin k) (Fin n) A}
    (hP : Function.Surjective P.mulVec) (hQ : Function.Surjective Q.mulVec) :
    ofMatrix P hP = ofMatrix Q hQ ↔ ∃ g : GL (Fin k) A, (g : Matrix (Fin k) (Fin k) A) * P = Q := by
  constructor
  · intro h
    have hker : LinearMap.ker P.mulVecLin = LinearMap.ker Q.mulVecLin := by
      rw [← toSubmodule_ofMatrix P hP, h, toSubmodule_ofMatrix]
    -- `Aᵏ ≃ Aⁿ ⧸ ker P = Aⁿ ⧸ ker Q ≃ Aᵏ`
    set e := (P.mulVecLin.quotKerEquivOfSurjective hP).symm ≪≫ₗ
      Submodule.quotEquivOfEq _ _ hker ≪≫ₗ Q.mulVecLin.quotKerEquivOfSurjective hQ
    refine ⟨Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e),
      Matrix.mulVecLin_injective ?_⟩
    rw [Matrix.mulVecLin_mul, ← Matrix.GeneralLinearGroup.coe_toLin, MulEquiv.apply_symm_apply]
    refine LinearMap.ext fun v ↦ ?_
    change e (P.mulVecLin v) = Q.mulVecLin v
    rw [← LinearMap.quotKerEquivOfSurjective_apply_mk P.mulVecLin hP v]
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact LinearMap.quotKerEquivOfSurjective_apply_mk _ hQ v
  · rintro ⟨g, rfl⟩
    ext : 1
    rw [toSubmodule_ofMatrix, toSubmodule_ofMatrix, Matrix.mulVecLin_mul,
      ← Matrix.GeneralLinearGroup.coe_toLin, LinearMap.ker_comp_of_ker_eq_bot]
    exact LinearMap.ker_eq_bot.2
      (LinearMap.GeneralLinearGroup.toLinearEquiv (Matrix.GeneralLinearGroup.toLin g)).injective

/-- **Every point over a local ring comes from a matrix.** Over a local ring `A`, the quotient of a
point of `G(k, Aⁿ; A)` is finite projective, hence free, of rank `k`; a basis identifies the
quotient map with a surjective `k × n` matrix. -/
theorem exists_ofMatrix_eq [IsLocalRing A] (N : G(k, Fin n → A; A)) :
    ∃ (P : Matrix (Fin k) (Fin n) A) (hP : Function.Surjective P.mulVec), ofMatrix P hP = N := by
  have : Module.Free A ((Fin n → A) ⧸ N.toSubmodule) := Module.free_of_flat_of_isLocalRing
  have hrank : Module.finrank A ((Fin n → A) ⧸ N.toSubmodule) = k := by
    have h := congrFun (Module.rankAtStalk_eq_finrank_of_free (R := A)
      (M := (Fin n → A) ⧸ N.toSubmodule)) (IsLocalRing.closedPoint A)
    simpa [N.rankAtStalk_eq] using h.symm
  set φ := (Module.finBasisOfFinrankEq A _ hrank).equivFun.toLinearMap ∘ₗ N.toSubmodule.mkQ
  have hφ : Function.Surjective φ := by
    rw [LinearMap.coe_comp]
    exact (LinearEquiv.surjective _).comp N.toSubmodule.mkQ_surjective
  have hφP := LinearMap.mulVecLin_toMatrix' φ
  have hsurj : Function.Surjective (LinearMap.toMatrix' φ).mulVec := fun u ↦
    (hφ u).imp fun v hv ↦ (congrFun congr(⇑$hφP) v).trans hv
  refine ⟨LinearMap.toMatrix' φ, hsurj, Grassmannian.ext ?_⟩
  rw [toSubmodule_ofMatrix, hφP, LinearEquiv.ker_comp, Submodule.ker_mkQ]

variable (A k n) in
/-- `k × n` matrices over `A` with a unit maximal minor, up to `GL_k(A)` acting on the left. -/
def unitMinorSetoid :
    Setoid {P : Matrix (Fin k) (Fin n) A //
      ∃ e : Fin k ↪ Fin n, IsUnit (P.submatrix id e).det} where
  r P Q := ∃ g : GL (Fin k) A, (g : Matrix (Fin k) (Fin k) A) * P.val = Q.val
  iseqv :=
    { refl P := ⟨1, by simp⟩
      symm := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, ← Matrix.mul_assoc, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, Matrix.one_mul]⟩
      trans := fun ⟨g, hg⟩ ⟨g', hg'⟩ ↦ ⟨g' * g, by rw [Units.val_mul, Matrix.mul_assoc, hg, hg']⟩ }

variable [IsLocalRing A]

/-- **The Grassmannian over a local ring.** For a local ring `A`, the points of `G(k, Aⁿ; A)` are
the `k × n` matrices with a unit `k × k` minor modulo `GL_k(A)` acting on the left; the point of
the class of `P` is the kernel of `P *ᵥ - : Aⁿ → Aᵏ`. -/
noncomputable def localEquiv : G(k, Fin n → A; A) ≃ Quotient (unitMinorSetoid A k n) :=
  (Equiv.ofBijective
    (Quotient.lift (fun P ↦ ofMatrix P.val
        (Matrix.mulVec_surjective_iff_exists_isUnit_det_submatrix.2 P.property))
      fun _ _ h ↦ (ofMatrix_eq_ofMatrix_iff _ _).2 h)
    ⟨by
        rintro ⟨P⟩ ⟨Q⟩ h
        exact Quotient.sound ((ofMatrix_eq_ofMatrix_iff _ _).1 h),
      fun N ↦ by
        obtain ⟨P, hP, rfl⟩ := exists_ofMatrix_eq N
        exact ⟨⟦⟨P, Matrix.mulVec_surjective_iff_exists_isUnit_det_submatrix.1 hP⟩⟧, rfl⟩⟩).symm

@[simp]
theorem localEquiv_symm_mk
    (P : {P : Matrix (Fin k) (Fin n) A // ∃ e : Fin k ↪ Fin n, IsUnit (P.submatrix id e).det}) :
    localEquiv.symm ⟦P⟧ = ofMatrix P.val
      (Matrix.mulVec_surjective_iff_exists_isUnit_det_submatrix.2 P.property) :=
  (rfl)

/-- **The Grassmannian functor of `Rⁿ` at a local algebra.** For a local `R`-algebra `A`, the value
`G(k, A ⊗[R] Rⁿ; A)` of the Grassmannian functor of `Rⁿ` is the set of `k × n` matrices over `A`
with a unit `k × k` minor modulo `GL_k(A)`, via `A ⊗[R] Rⁿ ≃ Aⁿ`. -/
noncomputable def functorObjLocalEquiv {R : Type*} [CommRing R] [Algebra R A] :
    G(k, A ⊗[R] (Fin n → R); A) ≃ Quotient (unitMinorSetoid A k n) :=
  (TensorProduct.piScalarRight R A A (Fin n)).grassmannianCongr.trans localEquiv

end Module.Grassmannian
