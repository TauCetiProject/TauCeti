/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.ConjAct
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

open Coalgebra TensorProduct WithConv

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
theorem toConv_comp_scalarConj (L : A →ₗ[R] B) (u : (WithConv (C →ₗ[R] R))ˣ)
    (f : WithConv (C →ₗ[R] A)) :
    toConv (L ∘ₗ (scalarConj u f).ofConv) = scalarConj u (toConv (L ∘ₗ f.ofConv)) := by
  have h : toConv (L ∘ₗ ((Algebra.ofId R A).convPostcomp (u : WithConv (C →ₗ[R] R)) * f).ofConv) =
      (Algebra.ofId R B).convPostcomp (u : WithConv (C →ₗ[R] R)) * toConv (L ∘ₗ f.ofConv) :=
    LinearMap.toConv_comp_convMul_of_forall L fun x y ↦ by
      simp [← Algebra.smul_def]
  rw [scalarConj_apply, scalarConj_apply, ← h]
  exact LinearMap.toConv_comp_convMul_of_forall L fun x y ↦ by
    simp [← Algebra.commutes, ← Algebra.smul_def]

/-- Conjugation by a functional commutes with postcomposition with an algebra homomorphism. -/
theorem convPostcomp_scalarConj (φ : A →ₐ[R] B) (u : (WithConv (C →ₗ[R] R))ˣ)
    (f : WithConv (C →ₗ[R] A)) :
    φ.convPostcomp (scalarConj u f) = scalarConj u (φ.convPostcomp f) :=
  toConv_comp_scalarConj φ.toLinearMap u f

/-- Precomposition with a coalgebra homomorphism pulls back the conjugating functional. -/
theorem convPrecomp_scalarConj (h : D →ₗc[R] C) (u : (WithConv (C →ₗ[R] R))ˣ)
    (f : WithConv (C →ₗ[R] A)) :
    h.convPrecomp (scalarConj u f) =
      scalarConj (Units.map (h.convPrecomp (A := R) : _ →* _) u) (h.convPrecomp f) := by
  have hc := DFunLike.congr_fun (h.convPrecomp_comp_convPostcomp (Algebra.ofId R A))
  simp only [AlgHom.comp_apply] at hc
  simp only [scalarConj_apply, map_mul, hc, ← map_inv, Units.coe_map, MonoidHom.coe_ofClass]

private theorem convPostcomp_tensorCounitRight (s : WithConv (C →ₗ[R] R)) :
    (Algebra.ofId R (A ⊗[R] B)).convPostcomp (tensorCounitRight R R C D s) =
      toConv (map ((Algebra.ofId R A).convPostcomp s).ofConv
        (1 : WithConv (D →ₗ[R] B)).ofConv) := by
  apply ofConv_injective
  ext c d
  simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
    ← smul_tmul', smul_smul, mul_comm]

private theorem convPostcomp_tensorCounitLeft (s : WithConv (D →ₗ[R] R)) :
    (Algebra.ofId R (A ⊗[R] B)).convPostcomp (tensorCounitLeft R R C D s) =
      toConv (map (1 : WithConv (C →ₗ[R] A)).ofConv
        ((Algebra.ofId R B).convPostcomp s).ofConv) := by
  apply ofConv_injective
  ext c d
  simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
    ← smul_tmul', smul_smul, mul_comm]

/-- Conjugation in the left factor of a tensor product of linear maps. -/
theorem toConv_map_scalarConj_left (u : (WithConv (C →ₗ[R] R))ˣ) (f : WithConv (C →ₗ[R] A))
    (g : WithConv (D →ₗ[R] B)) :
    toConv (map (scalarConj u f).ofConv g.ofConv) =
      scalarConj (Units.map (tensorCounitRight R R C D : _ →* _) u)
        (toConv (map f.ofConv g.ofConv)) := by
  simp only [scalarConj_apply, ← map_inv, Units.coe_map, MonoidHom.coe_ofClass,
    convPostcomp_tensorCounitRight, map_convMul_map, one_mul, mul_one]

/-- Conjugation in the right factor of a tensor product of linear maps. -/
theorem toConv_map_scalarConj_right (u : (WithConv (D →ₗ[R] R))ˣ) (f : WithConv (C →ₗ[R] A))
    (g : WithConv (D →ₗ[R] B)) :
    toConv (map f.ofConv (scalarConj u g).ofConv) =
      scalarConj (Units.map (tensorCounitLeft R R C D : _ →* _) u)
        (toConv (map f.ofConv g.ofConv)) := by
  simp only [scalarConj_apply, ← map_inv, Units.coe_map, MonoidHom.coe_ofClass,
    convPostcomp_tensorCounitLeft, map_convMul_map, one_mul, mul_one]

private theorem toConv_map_comp_comul (f : WithConv (C →ₗ[R] A)) :
    toConv (map f.ofConv f.ofConv ∘ₗ comul) =
      (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A).convPostcomp f *
        (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A).convPostcomp f := by
  ext c
  rw [(ℛ R c).convMul_apply]
  simp [← (ℛ R c).eq]

end WithConv

namespace CoalgHom

variable [Coalgebra R A] [Coalgebra R B]

/-- The conjugate `c ↦ Σ u(c₁) f(c₂) u⁻¹(c₃)` of a coalgebra homomorphism `f` by a
convolution-invertible functional `u`, as a coalgebra homomorphism. -/
noncomputable def scalarConj (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) : C →ₗc[R] A where
  toLinearMap := (WithConv.scalarConj u (toConv f.toLinearMap)).ofConv
  counit_comp := by
    apply toConv_injective
    have h : toConv (counit ∘ₗ f.toLinearMap) = (1 : WithConv (C →ₗ[R] R)) := by
      rw [f.counit_comp]
      ext
      simp
    rw [toConv_comp_scalarConj, ofConv_toConv, h, map_one]
    ext
    simp
  map_comp_comul := by
    apply toConv_injective
    rw [toConv_map_comp_comul, convPostcomp_scalarConj, convPostcomp_scalarConj, ← map_mul,
      ← toConv_map_comp_comul, toConv_comp_scalarConj, ofConv_toConv, f.map_comp_comul]

@[simp]
theorem coe_toLinearMap_scalarConj (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) :
    (f.scalarConj u : C →ₗ[R] A) = (WithConv.scalarConj u (toConv (f : C →ₗ[R] A))).ofConv :=
  (rfl)

theorem scalarConj_apply (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) (c : C) :
    f.scalarConj u c = WithConv.scalarConj u (toConv (f : C →ₗ[R] A)) c :=
  (rfl)

private theorem toConv_toLinearMap_injective :
    Function.Injective fun f : C →ₗc[R] A ↦ toConv (f : C →ₗ[R] A) :=
  toConv_injective.comp linearMapOfClass_injective

@[simp]
theorem scalarConj_one (f : C →ₗc[R] A) : f.scalarConj 1 = f :=
  toConv_toLinearMap_injective (DFunLike.congr_fun (map_one WithConv.scalarConj) _)

/-- Conjugation by `u` after conjugation by `v` is conjugation by `u * v`. -/
theorem scalarConj_scalarConj (u v : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) :
    (f.scalarConj v).scalarConj u = f.scalarConj (u * v) :=
  toConv_toLinearMap_injective (DFunLike.congr_fun (map_mul WithConv.scalarConj u v) _).symm

/-- A conjugate of `f` after a coalgebra homomorphism `h` is a conjugate of `f ∘ h`. -/
theorem scalarConj_comp (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) (h : D →ₗc[R] C) :
    (f.scalarConj u).comp h =
      (f.comp h).scalarConj (Units.map (h.convPrecomp (A := R) : _ →* _) u) :=
  toConv_toLinearMap_injective <|
    convPrecomp_scalarConj h u (toConv f.toLinearMap)

/-- The composite of the conjugate of `f` by `u` and the conjugate of `g` by `v` is the conjugate
of `f ∘ g` by `v * (u ∘ g)`. -/
theorem scalarConj_comp_scalarConj (u : (WithConv (B →ₗ[R] R))ˣ) (f : B →ₗc[R] A)
    (v : (WithConv (C →ₗ[R] R))ˣ) (g : C →ₗc[R] B) :
    (f.scalarConj u).comp (g.scalarConj v) =
      (f.comp g).scalarConj (v * Units.map (g.convPrecomp (A := R) : _ →* _) u) := by
  rw [← scalarConj_scalarConj, ← scalarConj_comp]
  exact toConv_toLinearMap_injective <|
    toConv_comp_scalarConj (f.scalarConj u).toLinearMap v (toConv g.toLinearMap)

/-- The conjugates of the identity compose like the conjugating functionals. -/
theorem id_scalarConj_comp_id_scalarConj (u v : (WithConv (A →ₗ[R] R))ˣ) :
    ((CoalgHom.id R A).scalarConj u).comp ((CoalgHom.id R A).scalarConj v) =
      (CoalgHom.id R A).scalarConj (v * u) := by
  rw [scalarConj_comp_scalarConj, convPrecomp_id]
  rfl

/-- Conjugation in the left factor of a tensor product of coalgebra homomorphisms. -/
theorem map_scalarConj_left (u : (WithConv (C →ₗ[R] R))ˣ) (f : C →ₗc[R] A) (g : D →ₗc[R] B) :
    Coalgebra.TensorProduct.map (f.scalarConj u) g = (Coalgebra.TensorProduct.map f g).scalarConj
      (Units.map (tensorCounitRight R R C D : _ →* _) u) :=
  toConv_toLinearMap_injective <|
    toConv_map_scalarConj_left u (toConv f.toLinearMap) (toConv g.toLinearMap)

/-- Conjugation in the right factor of a tensor product of coalgebra homomorphisms. -/
theorem map_scalarConj_right (u : (WithConv (D →ₗ[R] R))ˣ) (f : C →ₗc[R] A) (g : D →ₗc[R] B) :
    Coalgebra.TensorProduct.map f (g.scalarConj u) = (Coalgebra.TensorProduct.map f g).scalarConj
      (Units.map (tensorCounitLeft R R C D : _ →* _) u) :=
  toConv_toLinearMap_injective <|
    toConv_map_scalarConj_right u (toConv f.toLinearMap) (toConv g.toLinearMap)

end CoalgHom
