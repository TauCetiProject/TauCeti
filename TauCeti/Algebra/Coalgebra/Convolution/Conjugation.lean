/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import TauCeti.Algebra.Coalgebra.Convolution.Scalar
public import TauCeti.Algebra.Coalgebra.Repr
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
import TauCeti.Algebra.Coalgebra.Contraction

/-!
# Convolution conjugation by scalar functionals

For an `R`-coalgebra `C`, a convolution unit `u : C → R` acts on linear maps into any
`R`-module by `f ↦ (c ↦ Σ u(c₁) u⁻¹(c₃) • f(c₂))`. The two contractions commute by
coassociativity. For an algebra target this agrees with conjugation in the convolution algebra.

For a coalgebra target, without a multiplication, the same formula preserves coalgebra
homomorphisms. The composite and tensor laws give the associativity and gauge equivalences
of cocycle twists.

## References

* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS 82, §1.4 and §7.1.
-/

public section

open Coalgebra _root_.TensorProduct WithConv

open scoped TensorProduct

variable {R A B C D : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid D] [Module R D] [Coalgebra R D]

namespace WithConv

/-- Conjugation of linear maps by a convolution unit in the scalar dual. -/
noncomputable def convConj :
    (WithConv (C →ₗ[R] R))ˣ →* (WithConv (C →ₗ[R] A) ≃ₐ[R] WithConv (C →ₗ[R] A)) :=
  (MulSemiringAction.toAlgAut (ConjAct (WithConv (C →ₗ[R] A))ˣ) R (WithConv (C →ₗ[R] A))).comp
    (ConjAct.toConjAct.toMonoidHom.comp
      (Units.map ((Algebra.ofId R A).convPostcomp (C := C) : _ →* _)))

/-- Conjugation is multiplication by the scalar functional and its inverse. -/
theorem convConj_apply (u : (WithConv (C →ₗ[R] R))ˣ) (f : WithConv (C →ₗ[R] A)) :
    convConj u f = (Algebra.ofId R A).convPostcomp (u : WithConv (C →ₗ[R] R)) * f *
      (Algebra.ofId R A).convPostcomp (↑u⁻¹ : WithConv (C →ₗ[R] R)) :=
  (rfl)

/-- The conjugate of `f` by `u` is `c ↦ Σ u(c₁) u⁻¹(c₃) f(c₂)`. -/
theorem convConj_apply_eq_sum (u : (WithConv (C →ₗ[R] R))ˣ) (f : WithConv (C →ₗ[R] A)) {c : C}
    {ι : Type*} (r : Repr R c ι) {κ : ι → Type*} (s : ∀ i, Repr R (r.right i) (κ i)) :
    convConj u f c = ∑ i ∈ r.index, ∑ j ∈ (s i).index,
      ((u : WithConv (C →ₗ[R] R)) (r.left i) *
        (↑u⁻¹ : WithConv (C →ₗ[R] R)) ((s i).right j)) • f ((s i).left j) := by
  rw [convConj_apply, mul_assoc, r.convMul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(s i).convMul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [← Algebra.commutes, ← Algebra.smul_def, smul_smul, mul_comm]

end WithConv

namespace CoalgHom

open TauCeti.Comodule

section
variable {A B : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]

private def pair (f : C →ₗ[R] A) (g : C →ₗ[R] B) : C →ₗ[R] A ⊗[R] B :=
  TensorProduct.map f g ∘ₗ comul

private def leftScalar (u : C →ₗ[R] R) (f : C →ₗ[R] A) : C →ₗ[R] A :=
  (TensorProduct.lid R A).toLinearMap ∘ₗ pair u f

private def rightScalar (f : C →ₗ[R] A) (u : C →ₗ[R] R) : C →ₗ[R] A :=
  (TensorProduct.rid R A).toLinearMap ∘ₗ pair f u

private theorem pair_precomp (f : C →ₗ[R] A) (g : C →ₗ[R] B) (h : D →ₗc[R] C) :
    pair f g ∘ₗ h.toLinearMap = pair (f ∘ₗ h.toLinearMap) (g ∘ₗ h.toLinearMap) := by
  unfold pair
  rw [LinearMap.comp_assoc, ← h.map_comp_comul, ← LinearMap.comp_assoc, ← TensorProduct.map_comp]

private theorem left_eq (u : C →ₗ[R] R) (f : C →ₗ[R] A) :
    leftScalar u f = f ∘ₗ (TensorProduct.lid R C).toLinearMap ∘ₗ u.rTensor C ∘ₗ comul := by
  rw [leftScalar, pair, CoassocSimps.lid_comp_map_assoc, LinearMap.rTensor_def]

private theorem right_eq (f : C →ₗ[R] A) (u : C →ₗ[R] R) :
    rightScalar f u = f ∘ₗ coactComponent (M := C) u := by
  rw [rightScalar, pair, CoassocSimps.rid_comp_map_assoc]
  ext c
  simp [coactComponent_apply, LinearMap.tensorComponent_def, LinearMap.lTensor_def]

private theorem pair_left (u : C →ₗ[R] R) (f : C →ₗ[R] A) (g : C →ₗ[R] B) :
    pair (leftScalar u f) g = leftScalar u (pair f g) := by
  have h := LinearMap.comp_lid_rTensor_of_coassoc (comul (R := R) (A := C))
    Coalgebra.coassoc_apply u
  rw [left_eq, left_eq, pair, pair, LinearMap.comp_assoc, h]
  conv_rhs =>
    rw [← LinearMap.comp_assoc, LinearMap.rTensor_def, ← TensorProduct.map_comp, LinearMap.comp_id]

private theorem pair_right (f : C →ₗ[R] A) (g : C →ₗ[R] B) (u : C →ₗ[R] R) :
    pair f (rightScalar g u) = rightScalar (pair f g) u := by
  have h : comul ∘ₗ coactComponent (M := C) u =
      (coactComponent (M := C) u).lTensor C ∘ₗ comul := by
    apply LinearMap.ext
    intro x
    have e : coactComponent (M := C) u = LinearMap.tensorComponent u ∘ₗ comul := by
      ext z
      simp [coactComponent_apply]
    have hc := coact_coactComponent (M := C) u x
    rw [instSelf_coact, ← e] at hc
    exact hc
  rw [right_eq, right_eq, pair, pair, LinearMap.comp_assoc, h]
  rw [← LinearMap.comp_assoc, LinearMap.lTensor_def, ← TensorProduct.map_comp, LinearMap.comp_id]

private theorem pair_middle (f : C →ₗ[R] A) (u : C →ₗ[R] R) (g : C →ₗ[R] B) :
    pair (rightScalar f u) g = pair f (leftScalar u g) := by
  have h : (coactComponent (M := C) u).rTensor C ∘ₗ comul =
      (((TensorProduct.lid R C).toLinearMap ∘ₗ u.rTensor C ∘ₗ comul).lTensor C ∘ₗ comul) := by
    apply LinearMap.ext
    intro x
    simpa only [instSelf_coact, LinearMap.comp_apply] using
      rTensor_coactComponent_coact (M := C) u x
  rw [LinearMap.rTensor_def, LinearMap.lTensor_def] at h
  have e := congrArg (fun k ↦ TensorProduct.map f g ∘ₗ k) h
  simpa only [pair, right_eq, left_eq, ← LinearMap.comp_assoc, ← TensorProduct.map_comp,
    LinearMap.comp_id] using e

private theorem mul_left (u v : WithConv (C →ₗ[R] R)) :
    (u * v).ofConv = leftScalar u.ofConv v.ofConv := by
  have h : LinearMap.mul' R R = (TensorProduct.lid R R).toLinearMap :=
    TensorProduct.ext' fun x y ↦ by simp [smul_eq_mul]
  rw [LinearMap.convMul_def, ofConv_toConv, leftScalar, pair, h]

private theorem mul_right (u v : WithConv (C →ₗ[R] R)) :
    (u * v).ofConv = rightScalar u.ofConv v.ofConv := by
  rw [LinearMap.convMul_eq_comp_tensorComponent, right_eq]
  ext x
  simp [coactComponent_apply]

private theorem leftScalar_mul (u v : WithConv (C →ₗ[R] R)) (f : C →ₗ[R] A) :
    leftScalar (u * v).ofConv f = leftScalar u.ofConv (leftScalar v.ofConv f) := by
  rw [mul_left, leftScalar, pair_left, leftScalar, ← LinearMap.comp_assoc]
  have h' : (TensorProduct.lid R A).toLinearMap ∘ₗ (TensorProduct.lid R (R ⊗[R] A)).toLinearMap =
      (TensorProduct.lid R A).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (TensorProduct.lid R A).toLinearMap :=
    TensorProduct.ext' fun x y ↦ by simp
  rw [h', LinearMap.comp_assoc]
  simp only [leftScalar, pair, CoassocSimps.TensorProduct.map_comp_assoc,
    LinearMap.id_comp]

private theorem rightScalar_mul (u v : WithConv (C →ₗ[R] R)) (f : C →ₗ[R] A) :
    rightScalar f (u * v).ofConv = rightScalar (rightScalar f u.ofConv) v.ofConv := by
  have h (w : WithConv (C →ₗ[R] R)) :
      coactComponent (M := C) w.ofConv = convolutionAction w := by
    ext x
    rw [coactComponent_apply, convolutionAction_apply]
  simp only [right_eq, h, map_mul, Module.End.mul_eq_comp, LinearMap.comp_assoc]

private theorem leftScalar_rightScalar (u v : C →ₗ[R] R) (f : C →ₗ[R] A) :
    leftScalar u (rightScalar f v) = rightScalar (leftScalar u f) v := by
  rw [leftScalar, pair_right, right_eq, right_eq, leftScalar, LinearMap.comp_assoc]

/-- Convolution conjugation of a map into a module, by contracting both outer legs. -/
noncomputable def _root_.LinearMap.convConj (u : (WithConv (C →ₗ[R] R))ˣ)
    (f : C →ₗ[R] A) : C →ₗ[R] A :=
  leftScalar (u : WithConv (C →ₗ[R] R)).ofConv
    (rightScalar f (↑u⁻¹ : WithConv (C →ₗ[R] R)).ofConv)

theorem _root_.LinearMap.comp_convConj (k : A →ₗ[R] B) (u : (WithConv (C →ₗ[R] R))ˣ)
    (f : C →ₗ[R] A) : k ∘ₗ f.convConj u = (k ∘ₗ f).convConj u := by
  simp only [LinearMap.convConj, left_eq, right_eq, LinearMap.comp_assoc]

theorem _root_.LinearMap.convConj_apply_eq_sum (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗ[R] A) {c : C}
    {ι : Type*} (r : Repr R c ι) {κ : ι → Type*} (s : ∀ i, Repr R (r.right i) (κ i)) :
    LinearMap.convConj u f c = ∑ i ∈ r.index, ∑ j ∈ (s i).index,
      ((u : WithConv (C →ₗ[R] R)) (r.left i) *
        (↑u⁻¹ : WithConv (C →ₗ[R] R)) ((s i).right j)) • f ((s i).left j) := by
  rw [LinearMap.convConj, leftScalar, pair, LinearMap.comp_apply, LinearMap.comp_apply, ← r.eq]
  simp only [map_sum, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
    rightScalar, pair, LinearMap.comp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (s i).eq]
  simp [Finset.smul_sum, smul_smul]

private theorem leftScalar_counit (f : C →ₗ[R] A) : leftScalar counit f = f := by
  unfold leftScalar pair
  rw [CoassocSimps.map_counit_comp_comul_left]
  ext x
  simp

private theorem rightScalar_counit (f : C →ₗ[R] A) : rightScalar f counit = f := by
  rw [right_eq, coactComponent_counit, LinearMap.comp_id]

@[simp]
theorem _root_.LinearMap.convConj_one (f : C →ₗ[R] A) : f.convConj 1 = f := by
  simp only [LinearMap.convConj, inv_one, Units.val_one, LinearMap.ofConv_one_eq_counit,
    leftScalar_counit, rightScalar_counit]

/-- Successive convolution conjugations multiply the functionals. -/
theorem _root_.LinearMap.convConj_convConj (u v : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗ[R] A) :
    (f.convConj v).convConj u = f.convConj (u * v) := by
  simp only [LinearMap.convConj, mul_inv_rev, Units.val_mul, leftScalar_mul, rightScalar_mul,
    leftScalar_rightScalar]

/-- Conjugation after a coalgebra map pulls back the conjugating functional. -/
theorem _root_.LinearMap.convConj_comp (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗ[R] A)
    (h : D →ₗc[R] C) : f.convConj u ∘ₗ h.toLinearMap =
      (f ∘ₗ h.toLinearMap).convConj (Units.map (h.convPrecomp (A := R) : _ →* _) u) := by
  unfold LinearMap.convConj leftScalar rightScalar
  rw [LinearMap.comp_assoc, pair_precomp, LinearMap.comp_assoc, pair_precomp]
  simp [← map_inv]

private theorem conj_comul (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗ[R] A) :
    pair (LinearMap.convConj u f) (LinearMap.convConj u f) = LinearMap.convConj u (pair f f) := by
  unfold LinearMap.convConj
  rw [pair_left, pair_middle, ← leftScalar_mul, Units.inv_mul]
  have h : leftScalar (1 : WithConv (C →ₗ[R] R)).ofConv (rightScalar f
      (↑u⁻¹ : WithConv (C →ₗ[R] R)).ofConv) =
      rightScalar f (↑u⁻¹ : WithConv (C →ₗ[R] R)).ofConv := by
    simp only [LinearMap.convOne_def, ofConv_toConv, Algebra.linearMap_self, LinearMap.id_comp,
      leftScalar_counit]
  rw [h, pair_right]

end

variable {A B : Type*} [AddCommMonoid A] [Module R A] [Coalgebra R A]
  [AddCommMonoid B] [Module R B] [Coalgebra R B]

/-- Conjugation of a coalgebra homomorphism by a convolution unit. The outer two legs of the
iterated coproduct act as scalars on the image of the middle leg. -/
noncomputable def convConj (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) : C →ₗc[R] A where
  toLinearMap := LinearMap.convConj u f.toLinearMap
  counit_comp := by
    rw [LinearMap.comp_convConj, f.counit_comp]
    rw [LinearMap.convConj, ← LinearMap.ofConv_one_eq_counit, ← mul_right, ← mul_left,
      one_mul, Units.mul_inv, LinearMap.ofConv_one_eq_counit]
  map_comp_comul := by
    rw [LinearMap.comp_convConj, ← f.map_comp_comul]
    exact conj_comul u f.toLinearMap

private theorem convConj_toLinearMap (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) :
    (f.convConj u : C →ₗ[R] A) = LinearMap.convConj u (f : C →ₗ[R] A) := (rfl)

/-- The formula for conjugation on an iterated coproduct. -/
theorem convConj_apply_eq_sum (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) {c : C}
    {ι : Type*} (r : Repr R c ι) {κ : ι → Type*} (s : ∀ i, Repr R (r.right i) (κ i)) :
    f.convConj u c = ∑ i ∈ r.index, ∑ j ∈ (s i).index,
      ((u : WithConv (C →ₗ[R] R)) (r.left i) *
        (↑u⁻¹ : WithConv (C →ₗ[R] R)) ((s i).right j)) • f ((s i).left j) :=
  LinearMap.convConj_apply_eq_sum u f.toLinearMap r s

section
variable {A : Type*} [Semiring A] [Algebra R A] [Coalgebra R A]

@[simp]
theorem coe_toLinearMap_convConj (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) :
    (f.convConj u : C →ₗ[R] A) = (WithConv.convConj u (toConv (f : C →ₗ[R] A))).ofConv := by
  ext c
  rw [coe_linearMapOfClass]
  rw [convConj_apply_eq_sum u f (ℛ R c) (fun i ↦ ℛ R ((ℛ R c).right i))]
  exact (WithConv.convConj_apply_eq_sum u (toConv (f : C →ₗ[R] A)) (ℛ R c)
    (fun i ↦ ℛ R ((ℛ R c).right i))).symm

theorem convConj_apply (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) (c : C) :
    f.convConj u c = WithConv.convConj u (toConv (f : C →ₗ[R] A)) c :=
  DFunLike.congr_fun (coe_toLinearMap_convConj u f) c

end

@[simp]
theorem convConj_one (f : C →ₗc[R] A) : f.convConj 1 = f :=
  by
    apply linearMapOfClass_injective
    simp only [convConj_toLinearMap, LinearMap.convConj_one]

theorem convConj_convConj (u v : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) :
    (f.convConj v).convConj u = f.convConj (u * v) :=
  by
    apply linearMapOfClass_injective
    simp only [convConj_toLinearMap, LinearMap.convConj_convConj]

theorem convConj_comp (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) (h : D →ₗc[R] C) :
    (f.convConj u).comp h =
      (f.comp h).convConj (Units.map (h.convPrecomp (A := R) : _ →* _) u) :=
  by
    apply linearMapOfClass_injective
    simp only [comp_toLinearMap, convConj_toLinearMap]
    exact LinearMap.convConj_comp u f.toLinearMap h

/-- The composite of the conjugate of `f` by `u` and the conjugate of `g` by `v` is the conjugate
of `f ∘ g` by `v * (u ∘ g)`. -/
theorem convConj_comp_convConj (u : (WithConv (B →ₗ[R] R))ˣ) (f : B →ₗc[R] A)
    (v : (WithConv (C →ₗ[R] R))ˣ) (g : C →ₗc[R] B) :
    (f.convConj u).comp (g.convConj v) =
      (f.comp g).convConj (v * Units.map (g.convPrecomp (A := R) : _ →* _) u) := by
  rw [← convConj_convConj, ← convConj_comp]
  apply linearMapOfClass_injective
  simp only [comp_toLinearMap, convConj_toLinearMap, LinearMap.comp_convConj]

/-- Conjugation of the identity by `u` after conjugation by `v` gives conjugation by `v * u`. -/
theorem id_convConj_comp_id_convConj (u v : (WithConv (A →ₗ[R] R))ˣ) :
    ((CoalgHom.id R A).convConj u).comp ((CoalgHom.id R A).convConj v) =
      (CoalgHom.id R A).convConj (v * u) := by
  have h : Units.map ((CoalgHom.id R A).convPrecomp (A := R) : _ →* _) u = u :=
    Units.ext (by simp [convPrecomp_id])
  rw [convConj_comp_convConj, h, CoalgHom.id_comp]

/-- Conjugation of both factors uses the exterior product of the functionals. -/
theorem map_convConj (u : (WithConv (C →ₗ[R] R))ˣ) (v : (WithConv (D →ₗ[R] R))ˣ)
    (f : C →ₗc[R] A) (g : D →ₗc[R] B) :
    Coalgebra.TensorProduct.map (f.convConj u) (g.convConj v) =
      (Coalgebra.TensorProduct.map f g).convConj (mulTensorUnits u v) := by
  apply linearMapOfClass_injective
  apply TensorProduct.ext'
  intro c d
  rw [coe_linearMapOfClass, coe_linearMapOfClass, Coalgebra.TensorProduct.map_tmul]
  let r := ℛ R c
  let s := ℛ R d
  let r' := fun i ↦ ℛ R (r.right i)
  let s' := fun j ↦ ℛ R (s.right j)
  rw [convConj_apply_eq_sum u f r r', convConj_apply_eq_sum v g s s',
    convConj_apply_eq_sum (mulTensorUnits u v) (Coalgebra.TensorProduct.map f g)
      (Repr.tensorRepr r s) (fun p : (C × C) × (D × D) ↦ Repr.tensorRepr (r' p.1) (s' p.2))]
  simp only [Repr.tensorRepr_index, Repr.tensorRepr_left, Repr.tensorRepr_right, Finset.sum_product]
  simp only [TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (s := (r' i).index) (t := s.index)]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  simp [mulTensor_apply_tmul, smul_tmul', smul_smul, mul_assoc, mul_comm,
    mul_left_comm]

/-- Conjugation in the left factor of a tensor product of coalgebra homomorphisms. -/
theorem map_convConj_left (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) (g : D →ₗc[R] B) :
    Coalgebra.TensorProduct.map (f.convConj u) g = (Coalgebra.TensorProduct.map f g).convConj
      (Units.map (tensorCounitRight R R C D : _ →* _) u) :=
  by
    simpa only [mulTensorUnits_one_right, convConj_one] using map_convConj u 1 f g

/-- Conjugation in the right factor of a tensor product of coalgebra homomorphisms. -/
theorem map_convConj_right (u : (WithConv (D →ₗ[R] R))ˣ) (f : C →ₗc[R] A) (g : D →ₗc[R] B) :
    Coalgebra.TensorProduct.map f (g.convConj u) = (Coalgebra.TensorProduct.map f g).convConj
      (Units.map (tensorCounitLeft R R C D : _ →* _) u) :=
  by
    simpa only [mulTensorUnits_one_left, convConj_one] using map_convConj 1 u f g

end CoalgHom
