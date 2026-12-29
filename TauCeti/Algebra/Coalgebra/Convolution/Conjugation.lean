/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import TauCeti.Algebra.Coalgebra.Convolution.Scalar

/-!
# Convolution conjugation by scalar functionals

Let `C` be a coalgebra over `R` and `A` an `R`-algebra. A convolution-invertible functional
`u : C → R` acts on the linear maps `f : C → A` by conjugation in the convolution algebra,
`f ↦ (c ↦ Σ u(c₁) f(c₂) u⁻¹(c₃))`. If `A` is also a coalgebra and `f` is a coalgebra homomorphism,
then the conjugate is again a coalgebra homomorphism. Twisted products of bialgebras and the
isomorphisms between them have this form.

## Main definitions and results

* `WithConv.scalarConj`: the conjugation, a group homomorphism from the invertible functionals to
  the algebra automorphisms of the convolution algebra, with the formula
  `WithConv.scalarConj_apply_eq_sum`.
* `CoalgHom.scalarConj`: the conjugate of a coalgebra homomorphism.
* `CoalgHom.scalarConj_comp_scalarConj`: the composite of two conjugates is a conjugate of the
  composite.
* `CoalgHom.map_scalarConj_left`, `CoalgHom.map_scalarConj_right`: conjugation in one factor of a
  tensor product of coalgebra homomorphisms.

## References

* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS 82, §1.4 and §7.1.
-/

public section

open Coalgebra _root_.TensorProduct WithConv

open scoped TensorProduct

variable {R A B C D : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid D] [Module R D] [Coalgebra R D]

namespace WithConv

/-- Conjugation of linear maps `C → A` by a convolution-invertible functional `u : C → R`, in the
convolution algebra: `f ↦ u * f * u⁻¹`. -/
noncomputable def scalarConj :
    (WithConv (C →ₗ[R] R))ˣ →* (WithConv (C →ₗ[R] A) ≃ₐ[R] WithConv (C →ₗ[R] A)) :=
  (MulSemiringAction.toAlgAut (ConjAct (WithConv (C →ₗ[R] A))ˣ) R (WithConv (C →ₗ[R] A))).comp
    (ConjAct.toConjAct.toMonoidHom.comp
      (Units.map ((Algebra.ofId R A).convPostcomp (C := C) : _ →* _)))

/-- Conjugation is multiplication by the scalar functional and its inverse. -/
theorem scalarConj_apply (u : (WithConv (C →ₗ[R] R))ˣ) (f : WithConv (C →ₗ[R] A)) :
    scalarConj u f = (Algebra.ofId R A).convPostcomp (u : WithConv (C →ₗ[R] R)) * f *
      (Algebra.ofId R A).convPostcomp (↑u⁻¹ : WithConv (C →ₗ[R] R)) :=
  (rfl)

/-- The conjugate of `f` by `u` is `c ↦ Σ u(c₁) u⁻¹(c₃) f(c₂)`. -/
theorem scalarConj_apply_eq_sum (u : (WithConv (C →ₗ[R] R))ˣ) (f : WithConv (C →ₗ[R] A)) {c : C}
    {ι : Type*} (r : Repr R c ι) {κ : ι → Type*} (s : ∀ i, Repr R (r.right i) (κ i)) :
    scalarConj u f c = ∑ i ∈ r.index, ∑ j ∈ (s i).index,
      ((u : WithConv (C →ₗ[R] R)) (r.left i) *
        (↑u⁻¹ : WithConv (C →ₗ[R] R)) ((s i).right j)) • f ((s i).left j) := by
  rw [scalarConj_apply, mul_assoc, r.convMul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(s i).convMul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [← Algebra.commutes, ← Algebra.smul_def, smul_smul, mul_comm]

/-- Conjugation by a functional commutes with composition with a linear map. -/
theorem _root_.LinearMap.toConv_comp_scalarConj (L : A →ₗ[R] B) (u : (WithConv (C →ₗ[R] R))ˣ)
    (f : WithConv (C →ₗ[R] A)) :
    toConv (L ∘ₗ (scalarConj u f).ofConv) = scalarConj u (toConv (L ∘ₗ f.ofConv)) := by
  rw [scalarConj_apply, scalarConj_apply]
  apply ofConv_injective
  rw [ofConv_toConv]
  exact (LinearMap.comp_convMul_algebraLinearMap_comp L
    ((Algebra.ofId R A).convPostcomp (u : WithConv (C →ₗ[R] R)) * f)
    (↑u⁻¹ : WithConv (C →ₗ[R] R)).ofConv).trans
    (congrArg (fun k ↦ (toConv k * (Algebra.ofId R B).convPostcomp
      (↑u⁻¹ : WithConv (C →ₗ[R] R))).ofConv)
      (LinearMap.comp_algebraLinearMap_comp_convMul L (u : WithConv (C →ₗ[R] R)).ofConv f))

/-- Conjugation by a functional commutes with postcomposition with an algebra homomorphism. -/
theorem _root_.AlgHom.convPostcomp_scalarConj (φ : A →ₐ[R] B) (u : (WithConv (C →ₗ[R] R))ˣ)
    (f : WithConv (C →ₗ[R] A)) :
    φ.convPostcomp (scalarConj u f) = scalarConj u (φ.convPostcomp f) :=
  φ.toLinearMap.toConv_comp_scalarConj u f

/-- Precomposition with a coalgebra homomorphism pulls back the conjugating functional. -/
theorem _root_.CoalgHom.convPrecomp_scalarConj (h : D →ₗc[R] C) (u : (WithConv (C →ₗ[R] R))ˣ)
    (f : WithConv (C →ₗ[R] A)) :
    h.convPrecomp (scalarConj u f) =
      scalarConj (Units.map (h.convPrecomp (A := R) : _ →* _) u) (h.convPrecomp f) := by
  have hc := DFunLike.congr_fun (h.convPrecomp_comp_convPostcomp (Algebra.ofId R A))
  simp only [AlgHom.comp_apply] at hc
  simp only [scalarConj_apply, map_mul, hc, ← map_inv, Units.coe_map, MonoidHom.coe_ofClass]

/-- The exterior product of invertible functionals, with the two inverses taken legwise. -/
noncomputable def mulTensorUnits (u : (WithConv (C →ₗ[R] R))ˣ) (v : (WithConv (D →ₗ[R] R))ˣ) :
    (WithConv (C ⊗[R] D →ₗ[R] R))ˣ where
  val := mulTensor u v
  inv := mulTensor ↑u⁻¹ ↑v⁻¹
  val_inv := by rw [mulTensor_convMul, Units.mul_inv, Units.mul_inv, mulTensor_one_one]
  inv_val := by rw [mulTensor_convMul, Units.inv_mul, Units.inv_mul, mulTensor_one_one]

@[simp]
theorem coe_mulTensorUnits (u : (WithConv (C →ₗ[R] R))ˣ) (v : (WithConv (D →ₗ[R] R))ˣ) :
    (mulTensorUnits u v : WithConv (C ⊗[R] D →ₗ[R] R)) = mulTensor ↑u ↑v :=
  (rfl)

/-- Extending an exterior product to a tensor algebra extends each factor separately. -/
theorem convPostcomp_mulTensor (s : WithConv (C →ₗ[R] R)) (t : WithConv (D →ₗ[R] R)) :
    (Algebra.ofId R (A ⊗[R] B)).convPostcomp (mulTensor s t) =
      toConv (map ((Algebra.ofId R A).convPostcomp s).ofConv
        ((Algebra.ofId R B).convPostcomp t).ofConv) := by
  apply ofConv_injective
  ext c d
  simp [mulTensor_apply_tmul, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
    ← smul_tmul', smul_smul, mul_comm]

/-- Conjugating both tensor factors conjugates their tensor product by the exterior product. -/
theorem toConv_map_scalarConj (u : (WithConv (C →ₗ[R] R))ˣ) (v : (WithConv (D →ₗ[R] R))ˣ)
    (f : WithConv (C →ₗ[R] A)) (g : WithConv (D →ₗ[R] B)) :
    toConv (map (scalarConj u f).ofConv (scalarConj v g).ofConv) =
      scalarConj (mulTensorUnits u v) (toConv (map f.ofConv g.ofConv)) := by
  rw [scalarConj_apply, scalarConj_apply, scalarConj_apply]
  have h : (↑(mulTensorUnits u v)⁻¹ : WithConv (C ⊗[R] D →ₗ[R] R)) =
      mulTensor (↑u⁻¹ : WithConv (C →ₗ[R] R)) (↑v⁻¹ : WithConv (D →ₗ[R] R)) := (rfl)
  rw [h, convPostcomp_mulTensor]
  simp only [mulTensorUnits, convPostcomp_mulTensor, map_convMul_map]

/-- Conjugation in the left factor of a tensor product of linear maps. -/
theorem toConv_map_scalarConj_left (u : (WithConv (C →ₗ[R] R))ˣ) (f : WithConv (C →ₗ[R] A))
    (g : WithConv (D →ₗ[R] B)) :
    toConv (map (scalarConj u f).ofConv g.ofConv) =
      scalarConj (Units.map (tensorCounitRight R R C D : _ →* _) u)
        (toConv (map f.ofConv g.ofConv)) := by
  have h : mulTensorUnits u (1 : (WithConv (D →ₗ[R] R))ˣ) =
      Units.map (tensorCounitRight R R C D : _ →* _) u :=
    Units.ext (tensorCounitRight_apply _).symm
  simpa only [h, map_one, AlgEquiv.one_apply] using toConv_map_scalarConj u 1 f g

/-- Conjugation in the right factor of a tensor product of linear maps. -/
theorem toConv_map_scalarConj_right (u : (WithConv (D →ₗ[R] R))ˣ) (f : WithConv (C →ₗ[R] A))
    (g : WithConv (D →ₗ[R] B)) :
    toConv (map f.ofConv (scalarConj u g).ofConv) =
      scalarConj (Units.map (tensorCounitLeft R R C D : _ →* _) u)
        (toConv (map f.ofConv g.ofConv)) := by
  have h : mulTensorUnits (1 : (WithConv (C →ₗ[R] R))ˣ) u =
      Units.map (tensorCounitLeft R R C D : _ →* _) u :=
    Units.ext (tensorCounitLeft_apply _).symm
  simpa only [h, map_one, AlgEquiv.one_apply] using toConv_map_scalarConj 1 u f g

end WithConv

namespace CoalgHom

section
variable {A B E : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
  [AddCommMonoid E] [Module R E]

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

private theorem pair_postcomp (f : C →ₗ[R] A) (g : C →ₗ[R] B) (k : A →ₗ[R] E) :
    pair (k ∘ₗ f) g = TensorProduct.map k LinearMap.id ∘ₗ pair f g := by
  simp only [pair, ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp]

private theorem pair_postcomp_right (f : C →ₗ[R] A) (g : C →ₗ[R] B) (k : B →ₗ[R] E) :
    pair f (k ∘ₗ g) = TensorProduct.map LinearMap.id k ∘ₗ pair f g := by
  simp only [pair, ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp]

private theorem pair_assoc (f : C →ₗ[R] A) (g : C →ₗ[R] B) (h : C →ₗ[R] E) :
    pair (pair f g) h = (TensorProduct.assoc R A B E).symm.toLinearMap ∘ₗ pair f (pair g h) := by
  unfold pair
  rw [CoassocSimps.assoc_symm_comp_map_map_comp_assoc, ← LinearMap.lTensor_def,
    Coalgebra.coassoc_symm,
    LinearMap.rTensor_def, ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.comp_id]

private theorem pair_left (u : C →ₗ[R] R) (f : C →ₗ[R] A) (g : C →ₗ[R] B) :
    pair (leftScalar u f) g = leftScalar u (pair f g) := by
  rw [leftScalar, pair_postcomp, pair_assoc, leftScalar, ← LinearMap.comp_assoc]
  congr 1
  exact TensorProduct.ext_threefold' fun x y z ↦ by simp [TensorProduct.smul_tmul']

private theorem pair_right (f : C →ₗ[R] A) (g : C →ₗ[R] B) (u : C →ₗ[R] R) :
    pair f (rightScalar g u) = rightScalar (pair f g) u := by
  unfold rightScalar
  rw [pair_assoc, ← LinearMap.comp_assoc]
  rw [pair_postcomp_right]
  congr 1
  exact TensorProduct.ext_threefold' fun x y z ↦ by simp

private theorem pair_middle (f : C →ₗ[R] A) (u : C →ₗ[R] R) (g : C →ₗ[R] B) :
    pair (rightScalar f u) g = pair f (leftScalar u g) := by
  rw [rightScalar, pair_postcomp, pair_assoc, ← LinearMap.comp_assoc]
  rw [leftScalar, pair_postcomp_right]
  congr 1
  exact TensorProduct.ext_threefold' fun x y z ↦ by simp [TensorProduct.smul_tmul]

private theorem leftScalar_mul (u v : WithConv (C →ₗ[R] R)) (f : C →ₗ[R] A) :
    leftScalar (u * v).ofConv f = leftScalar u.ofConv (leftScalar v.ofConv f) := by
  have h : (u * v).ofConv = leftScalar u.ofConv v.ofConv := by
    rw [LinearMap.convMul_def, ofConv_toConv, leftScalar, pair]
    congr 1
  rw [h, leftScalar, pair_left, leftScalar, ← LinearMap.comp_assoc]
  have h' : (TensorProduct.lid R A).toLinearMap ∘ₗ (TensorProduct.lid R (R ⊗[R] A)).toLinearMap =
      (TensorProduct.lid R A).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (TensorProduct.lid R A).toLinearMap :=
    TensorProduct.ext' fun x y ↦ by simp
  rw [h', LinearMap.comp_assoc]
  simp only [leftScalar, pair, CoassocSimps.TensorProduct.map_comp_assoc,
    LinearMap.id_comp]

private theorem rightScalar_mul (u v : WithConv (C →ₗ[R] R)) (f : C →ₗ[R] A) :
    rightScalar f (u * v).ofConv = rightScalar (rightScalar f u.ofConv) v.ofConv := by
  have h : (u * v).ofConv = rightScalar u.ofConv v.ofConv := by
    rw [LinearMap.convMul_def, ofConv_toConv, rightScalar, pair]
    congr 1
    exact TensorProduct.ext' fun x y ↦ by simp [smul_eq_mul, mul_comm]
  rw [h, rightScalar, pair_right, rightScalar, ← LinearMap.comp_assoc]
  have h' : (TensorProduct.rid R A).toLinearMap ∘ₗ (TensorProduct.rid R (A ⊗[R] R)).toLinearMap =
      (TensorProduct.rid R A).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.rid R A).toLinearMap LinearMap.id :=
    TensorProduct.ext' fun x y ↦ by simp
  rw [h', LinearMap.comp_assoc]
  simp only [rightScalar, pair, CoassocSimps.TensorProduct.map_comp_assoc,
    LinearMap.id_comp]

private theorem leftScalar_rightScalar (u v : C →ₗ[R] R) (f : C →ₗ[R] A) :
    leftScalar u (rightScalar f v) = rightScalar (leftScalar u f) v := by
  rw [leftScalar, pair_right]
  unfold rightScalar
  rw [pair_left]
  unfold leftScalar
  rw [pair_assoc u f v]
  simp only [← LinearMap.comp_assoc]
  congr 1
  exact TensorProduct.ext_threefold' fun x y z ↦ by simp [smul_smul, mul_comm]

private noncomputable def sandwich (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗ[R] A) : C →ₗ[R] A :=
  leftScalar (u : WithConv (C →ₗ[R] R)).ofConv
    (rightScalar f (↑u⁻¹ : WithConv (C →ₗ[R] R)).ofConv)

private theorem sandwich_comp (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗ[R] A) (k : A →ₗ[R] B) :
    k ∘ₗ sandwich u f = sandwich u (k ∘ₗ f) := by
  have hl (a : C →ₗ[R] R) (g : C →ₗ[R] A) :
      k ∘ₗ leftScalar a g = leftScalar a (k ∘ₗ g) := by
    unfold leftScalar pair
    rw [CoassocSimps.lid_comp_map_assoc a g, CoassocSimps.lid_comp_map_assoc a (k ∘ₗ g),
      LinearMap.comp_assoc]
  have hr (a : C →ₗ[R] R) :
      k ∘ₗ rightScalar f a = rightScalar (k ∘ₗ f) a := by
    unfold rightScalar pair
    rw [CoassocSimps.rid_comp_map_assoc f a, CoassocSimps.rid_comp_map_assoc (k ∘ₗ f) a,
      LinearMap.comp_assoc]
  rw [sandwich, hl, hr, sandwich]

private theorem sandwich_apply (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗ[R] A) {c : C}
    {ι : Type*} (r : Repr R c ι) {κ : ι → Type*} (s : ∀ i, Repr R (r.right i) (κ i)) :
    sandwich u f c = ∑ i ∈ r.index, ∑ j ∈ (s i).index,
      ((u : WithConv (C →ₗ[R] R)) (r.left i) *
        (↑u⁻¹ : WithConv (C →ₗ[R] R)) ((s i).right j)) • f ((s i).left j) := by
  rw [sandwich, leftScalar, pair, LinearMap.comp_apply, LinearMap.comp_apply, ← r.eq]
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
  unfold rightScalar pair
  rw [CoassocSimps.map_counit_comp_comul_right]
  ext x
  simp

private theorem sandwich_comul (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗ[R] A) :
    pair (sandwich u f) (sandwich u f) = sandwich u (pair f f) := by
  unfold sandwich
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
noncomputable def scalarConj (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) : C →ₗc[R] A where
  toLinearMap := sandwich u f.toLinearMap
  counit_comp := by
    rw [sandwich_comp, f.counit_comp]
    have h : sandwich u (counit (R := R) (A := C)) =
        ((u : WithConv (C →ₗ[R] R)) * 1 * ↑u⁻¹).ofConv := by
      rw [mul_assoc, LinearMap.convMul_def, LinearMap.convMul_def, ofConv_toConv, ofConv_toConv]
      have hl : (LinearMap.mul' R R) = (TensorProduct.lid R R).toLinearMap :=
        TensorProduct.ext' fun x y ↦ by simp [smul_eq_mul]
      have hr : (TensorProduct.lid R R).toLinearMap = (TensorProduct.rid R R).toLinearMap :=
        TensorProduct.ext' fun x y ↦ by simp [smul_eq_mul, mul_comm]
      rw [hl]
      unfold sandwich leftScalar rightScalar pair
      rw [← hr]
      exact (rfl)
    rw [h, mul_one, Units.mul_inv]
    exact (rfl)
  map_comp_comul := by
    rw [sandwich_comp, ← f.map_comp_comul]
    exact sandwich_comul u f.toLinearMap

/-- The formula for conjugation on an iterated coproduct. -/
theorem scalarConj_apply_eq_sum (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) {c : C}
    {ι : Type*} (r : Repr R c ι) {κ : ι → Type*} (s : ∀ i, Repr R (r.right i) (κ i)) :
    f.scalarConj u c = ∑ i ∈ r.index, ∑ j ∈ (s i).index,
      ((u : WithConv (C →ₗ[R] R)) (r.left i) *
        (↑u⁻¹ : WithConv (C →ₗ[R] R)) ((s i).right j)) • f ((s i).left j) :=
  sandwich_apply u f.toLinearMap r s

section
variable {A : Type*} [Semiring A] [Algebra R A] [Coalgebra R A]

@[simp]
theorem coe_toLinearMap_scalarConj (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) :
    (f.scalarConj u : C →ₗ[R] A) = (WithConv.scalarConj u (toConv (f : C →ₗ[R] A))).ofConv := by
  ext c
  -- Expose the bundled map evaluation for the coproduct formula.
  change f.scalarConj u c = _
  rw [scalarConj_apply_eq_sum u f (ℛ R c) (fun i ↦ ℛ R ((ℛ R c).right i))]
  exact (WithConv.scalarConj_apply_eq_sum u (toConv (f : C →ₗ[R] A)) (ℛ R c)
    (fun i ↦ ℛ R ((ℛ R c).right i))).symm

theorem scalarConj_apply (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) (c : C) :
    f.scalarConj u c = WithConv.scalarConj u (toConv (f : C →ₗ[R] A)) c :=
  DFunLike.congr_fun (coe_toLinearMap_scalarConj u f) c

end

@[simp]
theorem scalarConj_one (f : C →ₗc[R] A) : f.scalarConj 1 = f := by
  apply linearMapOfClass_injective
  -- The coercions of the bundled maps expose their defining linear maps.
  change sandwich 1 f.toLinearMap = f.toLinearMap
  simp only [sandwich, inv_one, Units.val_one, LinearMap.convOne_def, ofConv_toConv,
    Algebra.linearMap_self, LinearMap.id_comp, leftScalar_counit, rightScalar_counit]

/-- Conjugation by `u` after conjugation by `v` is conjugation by `u * v`. -/
theorem scalarConj_scalarConj (u v : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) :
    (f.scalarConj v).scalarConj u = f.scalarConj (u * v) := by
  apply linearMapOfClass_injective
  -- The coercions of the bundled maps expose their defining linear maps.
  change sandwich u (sandwich v f.toLinearMap) = sandwich (u * v) f.toLinearMap
  simp only [sandwich, mul_inv_rev, Units.val_mul, leftScalar_mul, rightScalar_mul,
    leftScalar_rightScalar]

/-- A conjugate of `f` after a coalgebra homomorphism `h` is a conjugate of `f ∘ h`. -/
theorem scalarConj_comp (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) (h : D →ₗc[R] C) :
    (f.scalarConj u).comp h =
      (f.comp h).scalarConj (Units.map (h.convPrecomp (A := R) : _ →* _) u) := by
  apply linearMapOfClass_injective
  -- The coercions of the bundled maps expose their defining linear maps.
  change sandwich u f.toLinearMap ∘ₗ h.toLinearMap = sandwich _ (f.toLinearMap ∘ₗ h.toLinearMap)
  unfold sandwich leftScalar rightScalar
  rw [LinearMap.comp_assoc, pair_precomp, LinearMap.comp_assoc, pair_precomp]
  rfl

/-- The composite of the conjugate of `f` by `u` and the conjugate of `g` by `v` is the conjugate
of `f ∘ g` by `v * (u ∘ g)`. -/
theorem scalarConj_comp_scalarConj (u : (WithConv (B →ₗ[R] R))ˣ) (f : B →ₗc[R] A)
    (v : (WithConv (C →ₗ[R] R))ˣ) (g : C →ₗc[R] B) :
    (f.scalarConj u).comp (g.scalarConj v) =
      (f.comp g).scalarConj (v * Units.map (g.convPrecomp (A := R) : _ →* _) u) := by
  rw [← scalarConj_scalarConj, ← scalarConj_comp]
  apply linearMapOfClass_injective
  exact sandwich_comp v g.toLinearMap (f.scalarConj u).toLinearMap

/-- Conjugation of the identity by `u` after conjugation by `v` gives conjugation by `v * u`. -/
theorem id_scalarConj_comp_id_scalarConj (u v : (WithConv (A →ₗ[R] R))ˣ) :
    ((CoalgHom.id R A).scalarConj u).comp ((CoalgHom.id R A).scalarConj v) =
      (CoalgHom.id R A).scalarConj (v * u) := by
  rw [scalarConj_comp_scalarConj, convPrecomp_id]
  exact (rfl)

-- Mathlib's Repr.tmul assumes bialgebras. Here neither factor needs a multiplication.
private def tensorRepr {c : C} {d : D} {ι κ : Type*} (r : Repr R c ι) (s : Repr R d κ) :
    Repr R (c ⊗ₜ[R] d) (ι × κ) where
  index := r.index ×ˢ s.index
  left p := r.left p.1 ⊗ₜ s.left p.2
  right p := r.right p.1 ⊗ₜ s.right p.2
  eq := by
    simp [← r.eq, ← s.eq, TensorProduct.sum_tmul r.index, TensorProduct.tmul_sum,
      ← Finset.sum_product']

/-- Conjugation of both factors uses the exterior product of the functionals. -/
theorem map_scalarConj (u : (WithConv (C →ₗ[R] R))ˣ) (v : (WithConv (D →ₗ[R] R))ˣ)
    (f : C →ₗc[R] A) (g : D →ₗc[R] B) :
    Coalgebra.TensorProduct.map (f.scalarConj u) (g.scalarConj v) =
      (Coalgebra.TensorProduct.map f g).scalarConj (mulTensorUnits u v) := by
  apply linearMapOfClass_injective
  apply TensorProduct.ext'
  intro c d
  -- The tensor product of coalgebra maps is defined by the tensor product of linear maps.
  change f.scalarConj u c ⊗ₜ g.scalarConj v d =
    ((Coalgebra.TensorProduct.map f g).scalarConj (mulTensorUnits u v)) (c ⊗ₜ d)
  let r := ℛ R c
  let s := ℛ R d
  let r' := fun i ↦ ℛ R (r.right i)
  let s' := fun j ↦ ℛ R (s.right j)
  rw [scalarConj_apply_eq_sum u f r r', scalarConj_apply_eq_sum v g s s',
    scalarConj_apply_eq_sum (mulTensorUnits u v) (Coalgebra.TensorProduct.map f g)
      (tensorRepr r s) (fun p : (C × C) × (D × D) ↦ tensorRepr (r' p.1) (s' p.2))]
  simp only [tensorRepr, Finset.sum_product]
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
  simp [mulTensorUnits, mulTensor_apply_tmul, smul_tmul', smul_smul, mul_assoc, mul_comm,
    mul_left_comm]

/-- Conjugation in the left factor of a tensor product of coalgebra homomorphisms. -/
theorem map_scalarConj_left (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) (g : D →ₗc[R] B) :
    Coalgebra.TensorProduct.map (f.scalarConj u) g = (Coalgebra.TensorProduct.map f g).scalarConj
      (Units.map (tensorCounitRight R R C D : _ →* _) u) :=
  by
    have h : mulTensorUnits u (1 : (WithConv (D →ₗ[R] R))ˣ) =
        Units.map (tensorCounitRight R R C D : _ →* _) u :=
      Units.ext (tensorCounitRight_apply _).symm
    simpa only [h, scalarConj_one] using map_scalarConj u 1 f g

/-- Conjugation in the right factor of a tensor product of coalgebra homomorphisms. -/
theorem map_scalarConj_right (u : (WithConv (D →ₗ[R] R))ˣ) (f : C →ₗc[R] A) (g : D →ₗc[R] B) :
    Coalgebra.TensorProduct.map f (g.scalarConj u) = (Coalgebra.TensorProduct.map f g).scalarConj
      (Units.map (tensorCounitLeft R R C D : _ →* _) u) :=
  by
    have h : mulTensorUnits (1 : (WithConv (C →ₗ[R] R))ˣ) u =
        Units.map (tensorCounitLeft R R C D : _ →* _) u :=
      Units.ext (tensorCounitLeft_apply _).symm
    simpa only [h, scalarConj_one] using map_scalarConj 1 u f g

end CoalgHom
