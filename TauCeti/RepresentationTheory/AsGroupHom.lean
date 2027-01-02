/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
public import TauCeti.RepresentationTheory.OfGL
import TauCeti.Algebra.Group.Submonoid.Units
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# A representation as a homomorphism to the invertible endomorphisms

A representation `ρ` of a group `G` on a module `V` over `k` is also a group homomorphism
`Representation.asGroupHom` from `G` to the group `(V →ₗ[k] V)ˣ` of invertible endomorphisms of
`V`. This file collects basic facts about that homomorphism.

The centralizer of its image is the group of invertible equivariant endomorphisms of `ρ`
(`Representation.centralizerEquivUnits`).

A finite basis `b` of `V` identifies the invertible endomorphisms with the invertible matrices, so
`ρ` becomes a homomorphism `Representation.matrixHom ρ b : G →* GL ι k`, its **matrix form**.
Conversely `Representation.ofGL` makes a homomorphism to `GL ι k` act on `ι → k`, and the two
constructions are inverse to each other up to equivalence. Composing the matrix form with a
representation `ψ` of `GL ι k` gives a new representation `ψ.comp (ρ.matrixHom b)` of `G`, which up
to equivalence depends only on the equivalence class of `ρ`, and not on `b`.

## Main definitions

* `Representation.centralizerEquivUnits`: the centralizer of the image is the unit group of the
  algebra of endomorphisms of `ρ`.
* `Representation.matrixHom`: the matrix form of a representation in a basis.
* `Representation.matrixHomEquiv`: the coordinates in `b` are an equivalence from `ρ` to the
  action of its matrix form on `ι → k`.
* `Representation.Equiv.compMatrixHom`: equivalent representations, in any bases with the same
  index type, have equivalent composites with a representation of `GL ι k`.

## Main results

* `Representation.asGroupHom_injective`: for a faithful representation the homomorphism to the
  invertible endomorphisms is injective.
* `Representation.coe_matrixHom`: the matrix form is `g ↦ LinearMap.toMatrix b b (ρ g)`.
* `Representation.ker_matrixHom`, `Representation.finite_image_matrixHom_iff`: the matrix form has
  the kernel of the representation, and takes finitely many values on the same sets.
* `MonoidHom.matrixHom_ofGL`, `Representation.ofGL_matrixHom_basisFun`: in the standard basis of
  `ι → k`, taking the matrix form is inverse to `Representation.ofGL`.
* `Representation.exists_equiv_ofGL`: a representation of a group on a module with a finite basis is
  equivalent to `Representation.ofGL ρ'` for some `ρ'`.
* `Representation.Equiv.matrixHom_eq_conj_comp`: the matrix forms of equivalent representations
  are conjugate.
-/

public section

open scoped MatrixGroups

namespace Representation

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  (ρ : Representation k G V)

/-- A faithful representation of a group is injective as a homomorphism to the group of invertible
endomorphisms. -/
theorem asGroupHom_injective (hρ : Function.Injective ρ) : Function.Injective ρ.asGroupHom :=
  fun g h hgh ↦ hρ (by simpa only [asGroupHom_apply] using congrArg Units.val hgh)

/-- The centralizer of the image of `ρ` in the invertible endomorphisms consists of the units of the
commutant of the action of the monoid algebra. -/
private theorem centralizer_range_asGroupHom :
    Subgroup.centralizer (Set.range ρ.asGroupHom) =
      (Subalgebra.centralizer k (Set.range ρ.asAlgebraHom)).toSubmonoid.units := by
  have h : (Subalgebra.centralizer k (Set.range ρ.asAlgebraHom)).toSubmonoid =
      Submonoid.centralizer (Set.range ρ.asAlgebraHom) := by
    ext T
    rw [Subsemiring.mem_toSubmonoid, Subalgebra.mem_toSubsemiring,
      Subalgebra.mem_centralizer_iff, Submonoid.mem_centralizer_iff]
  ext u
  rw [h, Submonoid.mem_units_centralizer_iff, Subgroup.mem_centralizer_iff, Set.forall_mem_range]
  refine .trans (forall_congr' fun g ↦ ?_) ρ.mem_centralizer_range_asAlgebraHom_iff.symm
  rw [Units.ext_iff, Units.val_mul, Units.val_mul, asGroupHom_apply, commute_iff_eq, eq_comm]

/-- **The centralizer of the image of `ρ` is the unit group of the endomorphism algebra of `ρ`**:
an invertible linear map commutes with every `ρ g` exactly when it is an invertible endomorphism
of `ρ`. -/
noncomputable def centralizerEquivUnits :
    Subgroup.centralizer (Set.range ρ.asGroupHom) ≃* (IntertwiningMap ρ ρ)ˣ :=
  (MulEquiv.subgroupCongr (ρ.centralizer_range_asGroupHom)).trans <|
    (Submonoid.unitsEquivUnitsType _).trans
      (Units.mapEquiv (ρ.intertwiningMapEquivCentralizer.symm : _ ≃* IntertwiningMap ρ ρ))

@[simp]
theorem centralizerEquivUnits_apply_apply (u : Subgroup.centralizer (Set.range ρ.asGroupHom))
    (v : V) :
    (ρ.centralizerEquivUnits u : IntertwiningMap ρ ρ) v = (u : (V →ₗ[k] V)ˣ).val v := by
  rw [← IntertwiningMap.toLinearMap_apply, centralizerEquivUnits, MulEquiv.trans_apply,
    MulEquiv.trans_apply, Units.coe_mapEquiv, MulEquiv.coe_toMulEquiv,
    toLinearMap_intertwiningMapEquivCentralizer_symm_apply,
    Submonoid.val_unitsEquivUnitsType_apply_coe, Units.coeHom_apply, MulEquiv.subgroupCongr_apply]

@[simp]
theorem centralizerEquivUnits_symm_apply_apply (T : (IntertwiningMap ρ ρ)ˣ) (v : V) :
    (ρ.centralizerEquivUnits.symm T : (V →ₗ[k] V)ˣ).val v = (T : IntertwiningMap ρ ρ) v := by
  rw [← centralizerEquivUnits_apply_apply, MulEquiv.apply_symm_apply]

section MatrixHom

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k V)

/-- **The matrix form of a representation** in a finite basis `b` of its space: the homomorphism
to the invertible matrices sending `g` to the matrix of `ρ g` in the basis `b`. -/
noncomputable def matrixHom : G →* GL ι k :=
  (Units.map (LinearMap.toMatrixAlgEquiv b : Module.End k V →* Matrix ι ι k)).comp ρ.asGroupHom

/-- The matrix form of `ρ` at `g`, as an invertible matrix: the image of the invertible
endomorphism `ρ g` under the identification of endomorphisms with matrices. Its underlying matrix is
`Representation.coe_matrixHom`. -/
theorem matrixHom_apply (g : G) :
    ρ.matrixHom b g =
      Units.map (LinearMap.toMatrixAlgEquiv b : Module.End k V →* Matrix ι ι k) (ρ.toHomUnits g) :=
  (rfl)

/-- The matrix form of `ρ` at `g` is the matrix of `ρ g`. -/
@[simp]
theorem coe_matrixHom (g : G) : (ρ.matrixHom b g : Matrix ι ι k) = LinearMap.toMatrix b b (ρ g) :=
  (LinearMap.coe_unitsMap_toMatrixAlgEquiv b _).trans (by rw [asGroupHom_apply])

/-- Taking the matrix form commutes with restriction along a group homomorphism. -/
theorem matrixHom_comp {H : Type*} [Group H] (f : H →* G) :
    matrixHom (ρ.comp f) b = (ρ.matrixHom b).comp f :=
  MonoidHom.ext fun _ ↦ Units.ext <| by simp

/-- The matrix form of a representation has the same kernel as the representation. -/
@[simp]
theorem ker_matrixHom : (ρ.matrixHom b).ker = MonoidHom.ker ρ :=
  (MonoidHom.ker_comp_of_injective _ _
    (Units.map_injective (LinearMap.toMatrixAlgEquiv b).injective)).trans
      (MonoidHom.ker_toHomUnits ρ)

/-- The matrix form of a representation takes finitely many values on a set of group elements if and
only if the representation does. -/
theorem finite_image_matrixHom_iff {s : Set G} :
    (ρ.matrixHom b '' s).Finite ↔ (ρ '' s).Finite := by
  rw [← Set.finite_image_iff Units.val_injective.injOn,
    ← Set.finite_image_iff (s := ρ '' s) (LinearMap.toMatrix b b).injective.injOn]
  simp only [Set.image_image, coe_matrixHom]

/-- The matrix form, in the standard basis, of the representation on `ι → k` of a homomorphism to
`GL ι k` is that homomorphism. -/
@[simp]
theorem _root_.MonoidHom.matrixHom_ofGL (f : G →* GL ι k) :
    (ofGL f).matrixHom (Pi.basisFun k ι) = f :=
  MonoidHom.ext fun g ↦ Units.ext <| by
    simp [LinearMap.toMatrix_eq_toMatrix', Matrix.toLin'_apply']

/-- A representation on `ι → k` is the representation of its matrix form in the standard basis. -/
@[simp]
theorem ofGL_matrixHom_basisFun (σ : Representation k G (ι → k)) :
    ofGL (σ.matrixHom (Pi.basisFun k ι)) = σ :=
  MonoidHom.ext fun g ↦ by
    simp [LinearMap.toMatrix_eq_toMatrix', Matrix.toLin'_apply']

/-- **A representation is equivalent to its matrix form** acting on `ι → k`, by the coordinates in
the basis `b`. -/
noncomputable def matrixHomEquiv : ρ.Equiv (ofGL (ρ.matrixHom b)) :=
  .mk b.equivFun fun g ↦ LinearMap.ext fun v ↦ by
    simpa [Matrix.toLin'_apply'] using (LinearMap.toMatrix_mulVec_repr b b (ρ g) v).symm

@[simp]
theorem matrixHomEquiv_apply (v : V) : ρ.matrixHomEquiv b v = b.equivFun v :=
  (rfl)

/-- The inverse of `Representation.matrixHomEquiv` sends a column of coordinates to the vector with
these coordinates in the basis `b`. -/
@[simp]
theorem matrixHomEquiv_symm_apply (x : ι → k) :
    (ρ.matrixHomEquiv b).symm x = b.equivFun.symm x :=
  (rfl)

/-- **The matrices of a representation.** A representation of a group on a free module with a finite
basis indexed by `ι` is equivalent to the representation of a homomorphism into `GL_ι(k)`. -/
theorem exists_equiv_ofGL (b : Module.Basis ι k V) :
    ∃ ρ' : G →* GL ι k, Nonempty (ρ.Equiv (ofGL ρ')) :=
  ⟨ρ.matrixHom b, ⟨ρ.matrixHomEquiv b⟩⟩

end MatrixHom

namespace Equiv

variable {ρ} {W : Type*} [AddCommMonoid W] [Module k W] {σ : Representation k G W}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The matrix forms of equivalent representations are conjugate**, by the matrix of the
equivalence. For the identity equivalence this is the effect of a change of basis. -/
theorem matrixHom_eq_conj_comp (e : ρ.Equiv σ) (b : Module.Basis ι k V)
    (c : Module.Basis ι k W) :
    σ.matrixHom c =
      (MulAut.conj (e.toLinearEquiv.toMatrixGL b c)).toMonoidHom.comp (ρ.matrixHom b) := by
  refine MonoidHom.ext fun g ↦ ?_
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, eq_mul_inv_iff_mul_eq]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, coe_matrixHom, coe_matrixHom]
  exact (e.toLinearEquiv.toMatrixGL_mul_toMatrix_of_comp_eq b c (e.isIntertwining' g)).symm

/-- **Composites with equivalent representations are equivalent**: for `e : ρ ≃ σ`, any bases of
the two spaces with the same index type `ι`, and a representation `ψ` of `GL ι k` over any
semiring `R`, the matrix of `e` acts through `ψ` as an equivalence between the two
composites. For the identity equivalence this says that a composite does not depend on the
basis. -/
noncomputable def compMatrixHom (e : ρ.Equiv σ) (b : Module.Basis ι k V)
    (c : Module.Basis ι k W) {R U : Type*} [Semiring R] [AddCommMonoid U] [Module R U]
    (ψ : Representation R (GL ι k) U) :
    Representation.Equiv (ψ.comp (ρ.matrixHom b)) (ψ.comp (σ.matrixHom c)) :=
  (ψ.compConjEquiv (ρ.matrixHom b) (e.toLinearEquiv.toMatrixGL b c)).trans
    (.ofEq (by rw [e.matrixHom_eq_conj_comp b c]))

@[simp]
theorem compMatrixHom_apply (e : ρ.Equiv σ) (b : Module.Basis ι k V) (c : Module.Basis ι k W)
    {R U : Type*} [Semiring R] [AddCommMonoid U] [Module R U]
    (ψ : Representation R (GL ι k) U) (u : U) :
    e.compMatrixHom b c ψ u = ψ (e.toLinearEquiv.toMatrixGL b c) u := by
  rw [compMatrixHom, trans_apply, ofEq_apply, compConjEquiv_apply]

/-- The inverse of the equivalence of composites induced by `e` is the one induced by `e.symm`. -/
@[simp]
theorem compMatrixHom_symm (e : ρ.Equiv σ) (b : Module.Basis ι k V) (c : Module.Basis ι k W)
    {R U : Type*} [Semiring R] [AddCommMonoid U] [Module R U]
    (ψ : Representation R (GL ι k) U) :
    (e.compMatrixHom b c ψ).symm = e.symm.compMatrixHom c b ψ := by
  have h : e.symm.toLinearEquiv.toMatrixGL c b = (e.toLinearEquiv.toMatrixGL b c)⁻¹ :=
    (LinearEquiv.inv_toMatrixGL b c e.toLinearEquiv).symm
  refine ext (funext fun u ↦ (e.compMatrixHom b c ψ).toLinearEquiv.symm_apply_eq.mpr ?_)
  rw [toLinearEquiv_apply, coe_toIntertwiningMap, compMatrixHom_apply, compMatrixHom_apply, h,
    self_inv_apply]

/-- The equivalence of composites induced by the identity of `ρ`, in one and the same basis, is the
identity. -/
@[simp]
theorem compMatrixHom_refl (b : Module.Basis ι k V) {R U : Type*} [Semiring R]
    [AddCommMonoid U] [Module R U] (ψ : Representation R (GL ι k) U) :
    (Equiv.refl ρ).compMatrixHom b b ψ = .refl (ψ.comp (ρ.matrixHom b)) := by
  have h : (Equiv.refl ρ).toLinearEquiv.toMatrixGL b b = 1 :=
    LinearEquiv.toMatrixGL_refl b
  exact ext (funext fun u ↦ by simp [h])

/-- The equivalences of composites induced by `e` and `f` compose to the one induced by
`e.trans f`, whatever the basis of the middle space. -/
@[simp]
theorem compMatrixHom_trans {X : Type*} [AddCommMonoid X] [Module k X] {τ : Representation k G X}
    (e : ρ.Equiv σ) (f : σ.Equiv τ) (b : Module.Basis ι k V) (c : Module.Basis ι k W)
    (d : Module.Basis ι k X) {R U : Type*} [Semiring R] [AddCommMonoid U] [Module R U]
    (ψ : Representation R (GL ι k) U) :
    (e.compMatrixHom b c ψ).trans (f.compMatrixHom c d ψ) = (e.trans f).compMatrixHom b d ψ := by
  have h : (e.trans f).toLinearEquiv.toMatrixGL b d =
      f.toLinearEquiv.toMatrixGL c d * e.toLinearEquiv.toMatrixGL b c :=
    LinearEquiv.toMatrixGL_trans b c d e.toLinearEquiv f.toLinearEquiv
  exact ext (funext fun u ↦ by simp [h])

end Equiv

end Representation
