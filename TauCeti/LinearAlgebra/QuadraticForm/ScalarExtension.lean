/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basis
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import TauCeti.LinearAlgebra.PerfectPairing.BaseChange
public import TauCeti.LinearAlgebra.QuadraticForm.TotallyIsotropic
import TauCeti.LinearAlgebra.QuadraticForm.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Range
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Scalar extension of quadratic forms without inverting two

For a quadratic form `Q` on an `R`-module `M` and a commutative `R`-algebra `A`,
`Q.scalarExtension A` is the unique quadratic form on `A ⊗[R] M` taking the value
`algebraMap R A (Q m)` on each `1 ⊗ₜ m`. Its value on `a ⊗ₜ m` is `Q m • (a * a)`.

This extends forms over rings such as the 2-adic integers where division by two
is unavailable. In characteristic two the polar form alone need not determine the
quadratic form. The construction extends a bilinear representative on a free
presentation and descends the resulting quadratic form to the tensor product.

* `QuadraticForm.eq_scalarExtension_iff` characterizes the result independently of
  the presentation by its values on `1 ⊗ₜ m`.
* `QuadraticForm.polarBilin_scalarExtension` identifies the full polar with the
  scalar extension of the pairing over any commutative ring, with no assumption on `2`.
* `QuadraticForm.isPerfPair_polarBilin_scalarExtension` preserves perfectness of the
  full polar on finite projective modules.
* `QuadraticMap.IsTotallyIsotropic.scalarExtension` preserves vanishing on a submodule.
* `QuadraticForm.cancelScalarExtension` identifies extension in two steps with
  extension in one.
* `QuadraticForm.scalarExtension_rTensor`: the extension is natural in the algebra.
* `QuadraticMap.IsometryEquiv.scalarExtension` transports isometries along the
  same scalar extension, preserving identities, composition and inverses.
* `LinearMap.BilinForm.toQuadraticMap_baseChange` relates extension of bilinear forms
  to extension of their quadratic forms.
* `QuadraticForm.nondegenerate_polarBilin_scalarExtension_iff` treats the polar
  on finite free modules along injective maps of domains.
* `QuadraticForm.nondegenerate_scalarExtension_iff` treats quadratic nondegeneracy
  over nonzero reduced algebras over a field.
* `QuadraticForm.scalarExtension_eq_baseChange` shows that the extension agrees
  with Mathlib's `QuadraticForm.baseChange` when `2` is invertible in the base ring.
-/

public section

noncomputable section

open TensorProduct

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

namespace QuadraticForm

section Free

variable [Module.Free R M]

variable (A) in
private def freeBaseChange (Q : QuadraticForm R M) : QuadraticForm A (A ⊗[R] M) :=
  (LinearMap.BilinForm.baseChange A
    (LinearMap.BilinMap.toQuadraticMap_surjective Q).choose).toQuadraticMap

private theorem freeBaseChange_tmul (Q : QuadraticForm R M) (a : A) (m : M) :
    Q.freeBaseChange A (a ⊗ₜ m) = Q m • (a * a) := by
  rw [freeBaseChange, LinearMap.BilinMap.toQuadraticMap_apply,
    LinearMap.BilinForm.baseChange_tmul, ← LinearMap.BilinMap.toQuadraticMap_apply,
    (LinearMap.BilinMap.toQuadraticMap_surjective Q).choose_spec]

end Free

private theorem ker_baseChange_le_radical [Module.Free R N] (Q : QuadraticForm R M)
    (f : N →ₗ[R] M) (hf : Function.Surjective f) :
    (f.baseChange A).ker ≤ (freeBaseChange A (Q.comp f)).radical := by
  rw [LinearMap.ker_baseChange_of_surjective A f hf]
  refine Submodule.baseChange_le_iff_le_comap.mpr fun x hx ↦ ?_
  have h := LinearMap.mem_ker.mp hx
  refine QuadraticMap.mem_radical_iff.mpr ⟨?_, ?_⟩
  · simp [freeBaseChange_tmul, h]
  · apply LinearMap.ext_one_tmul
    intro y
    simp [QuadraticMap.polar, ← tmul_add, freeBaseChange_tmul, h]

variable (A) in
/-- The scalar extension of `Q` to a commutative `R`-algebra `A` takes the value
`Q m • (a * a)` on `a ⊗ₜ m` (`scalarExtension_tmul`). It is the unique quadratic form
taking the value `algebraMap R A (Q m)` on every `1 ⊗ₜ m` (`eq_scalarExtension_iff`).
When `2` is invertible in `R`, it agrees with `Q.baseChange A` (`scalarExtension_eq_baseChange`). -/
def scalarExtension (Q : QuadraticForm R M) : QuadraticForm A (A ⊗[R] M) :=
  let f := Finsupp.linearCombination R (id : M → M)
  have hf := Finsupp.linearCombination_id_surjective R M
  (freeBaseChange A (Q.comp f)).liftOfSurjective (f.baseChange A)
    (f.baseChange_surjective A hf) (ker_baseChange_le_radical Q f hf)

/-- Evaluate the extended form on a pure tensor. -/
@[simp]
theorem scalarExtension_tmul (Q : QuadraticForm R M) (a : A) (m : M) :
    Q.scalarExtension A (a ⊗ₜ m) = Q m • (a * a) := by
  obtain ⟨x, rfl⟩ := Finsupp.linearCombination_id_surjective R M m
  rw [scalarExtension, ← LinearMap.baseChange_tmul, QuadraticMap.liftOfSurjective_apply,
    freeBaseChange_tmul, QuadraticMap.comp_apply]

/-- Restriction to the original vectors recovers the original values in the algebra. -/
theorem scalarExtension_one_tmul (Q : QuadraticForm R M) (m : M) :
    Q.scalarExtension A (1 ⊗ₜ m) = algebraMap R A (Q m) := by
  simp [Algebra.smul_def]

/-- The extension is uniquely determined by its values on the original module. -/
theorem eq_scalarExtension_iff {Q : QuadraticForm R M} {P : QuadraticForm A (A ⊗[R] M)} :
    P = Q.scalarExtension A ↔ ∀ m, P (1 ⊗ₜ m) = algebraMap R A (Q m) := by
  constructor
  · rintro rfl
    exact scalarExtension_one_tmul Q
  · exact fun h ↦ baseChange_ext fun m ↦ (h m).trans (scalarExtension_one_tmul Q m).symm

/-- The scalar extension of `Q` takes the value `algebraMap R A (Q (b i))` on the extended
basis vector `b.baseChange A i`. -/
theorem scalarExtension_basis_baseChange (Q : QuadraticForm R M) {ι : Type*}
    (b : Module.Basis ι R M) (i : ι) :
    Q.scalarExtension A (b.baseChange A i) = algebraMap R A (Q (b i)) := by
  rw [Module.Basis.baseChange_apply, scalarExtension_one_tmul]

/-- The quadratic form of the base change of a bilinear form `B` is the scalar
extension of the quadratic form of `B`. -/
theorem _root_.LinearMap.BilinForm.toQuadraticMap_baseChange
    (B : LinearMap.BilinForm R M) :
    (B.baseChange A).toQuadraticMap = scalarExtension A B.toQuadraticMap :=
  eq_scalarExtension_iff.mpr fun m ↦ by
    simpa only [LinearMap.BilinMap.toQuadraticMap_apply] using
      B.baseChange_one_tmul_one_tmul (A := A) m m

/-- When two is invertible this is Mathlib's scalar extension. -/
theorem scalarExtension_eq_baseChange [Invertible (2 : R)] (Q : QuadraticForm R M) :
    Q.scalarExtension A = Q.baseChange A :=
  (eq_scalarExtension_iff.mpr (baseChange_one_tmul Q)).symm

variable (A) in
/-- Scalar extension preserves the zero form. -/
@[simp]
theorem scalarExtension_zero : (0 : QuadraticForm R M).scalarExtension A = 0 :=
  (eq_scalarExtension_iff.mpr fun m ↦ by simp).symm

/-- Scalar extension preserves pointwise addition of forms. -/
@[simp]
theorem scalarExtension_add (Q P : QuadraticForm R M) :
    (Q + P).scalarExtension A = Q.scalarExtension A + P.scalarExtension A :=
  (eq_scalarExtension_iff.mpr fun m ↦ by
    simp only [add_apply, scalarExtension_one_tmul, map_add]).symm

/-- Scalar extension preserves negation of forms. -/
@[simp]
theorem scalarExtension_neg (Q : QuadraticForm R M) :
    (-Q).scalarExtension A = -(Q.scalarExtension A) :=
  (eq_scalarExtension_iff.mpr fun m ↦ by
    simp only [neg_apply, scalarExtension_one_tmul, map_neg]).symm

/-- Scalar extension preserves subtraction of forms. -/
@[simp]
theorem scalarExtension_sub (Q P : QuadraticForm R M) :
    (Q - P).scalarExtension A = Q.scalarExtension A - P.scalarExtension A :=
  (eq_scalarExtension_iff.mpr fun m ↦ by
    simp only [sub_apply, scalarExtension_one_tmul, map_sub]).symm

/-- Scalar extension transports coefficients along the algebra map. -/
@[simp]
theorem scalarExtension_smul (r : R) (Q : QuadraticForm R M) :
    (r • Q).scalarExtension A = algebraMap R A r • Q.scalarExtension A :=
  (eq_scalarExtension_iff.mpr fun m ↦ by
    simp only [smul_apply, scalarExtension_one_tmul, smul_eq_mul, map_mul]).symm

/-- Scalar extension commutes with pullback along a linear map. -/
theorem scalarExtension_comp (Q : QuadraticForm R N) (f : M →ₗ[R] N) :
    scalarExtension A (Q.comp f) = (Q.scalarExtension A).comp (f.baseChange A) := by
  symm
  apply eq_scalarExtension_iff.mpr
  intro m
  simp [Algebra.smul_def]

variable (A) in
/-- The extension of a totally isotropic submodule is totally isotropic, even when the
extended inclusion is not injective. -/
theorem _root_.QuadraticMap.IsTotallyIsotropic.scalarExtension {Q : QuadraticForm R M}
    {L : Submodule R M} (h : Q.IsTotallyIsotropic L) :
    (Q.scalarExtension A).IsTotallyIsotropic (L.baseChange A) := by
  have hz : Q.comp L.subtype = 0 := QuadraticMap.ext fun x ↦ h.apply_eq_zero x.property
  rw [Submodule.baseChange, LinearMap.range_eq_map, ← QuadraticMap.isTotallyIsotropic_comp_iff,
    ← scalarExtension_comp, hz, scalarExtension_zero]
  simp [QuadraticMap.isTotallyIsotropic_iff]

/-- Taking the full polar pairing commutes with scalar extension. -/
@[simp]
theorem polarBilin_scalarExtension (Q : QuadraticForm R M) :
    (Q.scalarExtension A).polarBilin = LinearMap.BilinForm.baseChange A Q.polarBilin := by
  ext m n
  simp [QuadraticMap.polar, ← tmul_add, Algebra.smul_def]

/-- A perfect full polar on a finite projective module stays perfect under arbitrary
scalar extension, including reduction in characteristic two. -/
instance isPerfPair_polarBilin_scalarExtension [Module.Finite R M] [Module.Projective R M]
    (Q : QuadraticForm R M) [Q.polarBilin.IsPerfPair] :
    (Q.scalarExtension A).polarBilin.IsPerfPair := by
  rw [polarBilin_scalarExtension]
  infer_instance

/-- Polarization after scalar extension, evaluated on pure tensors. -/
@[simp]
theorem polar_scalarExtension_tmul (Q : QuadraticForm R M) (a a' : A) (m m' : M) :
    QuadraticMap.polar (Q.scalarExtension A) (a ⊗ₜ m) (a' ⊗ₜ m') =
      QuadraticMap.polar Q m m' • (a * a') := by
  rw [← QuadraticMap.polarBilin_apply_apply, polarBilin_scalarExtension,
    LinearMap.BilinForm.baseChange_tmul, QuadraticMap.polarBilin_apply_apply]

section Tower

variable (K : Type*) (A : Type*) [CommRing K] [CommRing A] [Algebra R K] [Algebra R A] [Algebra K A]
  [IsScalarTower R K A]

/-- **Scalar extension in two steps.** For a `K`-algebra `A`, the scalar extension to `A` of the
scalar extension of `Q` to `K` is the scalar extension of `Q` to `A`, along the canonical
equivalence `A ⊗[K] (K ⊗[R] M) ≃ A ⊗[R] M`. -/
def cancelScalarExtension (Q : QuadraticForm R M) :
    ((Q.scalarExtension K).scalarExtension A).IsometryEquiv (Q.scalarExtension A) where
  toLinearEquiv := AlgebraTensorModule.cancelBaseChange R K A A M
  map_app' x := by
    have h : ((Q.scalarExtension K).scalarExtension A).comp
        (AlgebraTensorModule.cancelBaseChange R K A A M).symm.toLinearMap =
          Q.scalarExtension A :=
      eq_scalarExtension_iff.mpr fun m ↦ by
        rw [QuadraticMap.comp_apply, LinearEquiv.coe_toLinearMap,
          AlgebraTensorModule.cancelBaseChange_symm_tmul, scalarExtension_one_tmul,
          scalarExtension_one_tmul, ← IsScalarTower.algebraMap_apply]
    -- The inherited `toFun` field is the function of the canonical linear equivalence.
    change Q.scalarExtension A (AlgebraTensorModule.cancelBaseChange R K A A M x) = _
    rw [← h, QuadraticMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

/-- The linear equivalence underlying scalar extension in two steps is Mathlib's canonical
cancellation. -/
@[simp]
theorem cancelScalarExtension_toLinearEquiv (Q : QuadraticForm R M) :
    (cancelScalarExtension K A Q).toLinearEquiv =
      AlgebraTensorModule.cancelBaseChange R K A A M :=
  (rfl)

/-- The linear equivalence underlying the inverse of scalar extension in two steps is the inverse of
the canonical cancellation. -/
@[simp]
theorem cancelScalarExtension_symm_toLinearEquiv (Q : QuadraticForm R M) :
    (cancelScalarExtension K A Q).symm.toLinearEquiv =
      (AlgebraTensorModule.cancelBaseChange R K A A M).symm :=
  (rfl)

/-- On pure tensors, scalar extension in two steps multiplies the intermediate scalar into the
outer factor. -/
@[simp]
theorem cancelScalarExtension_tmul (Q : QuadraticForm R M) (a : A) (c : K) (m : M) :
    cancelScalarExtension K A Q (a ⊗ₜ (c ⊗ₜ m)) = (c • a) ⊗ₜ m :=
  AlgebraTensorModule.cancelBaseChange_tmul R K A a m c

/-- On pure tensors, the inverse of scalar extension in two steps inserts the intermediate unit
tensor. -/
@[simp]
theorem cancelScalarExtension_symm_tmul (Q : QuadraticForm R M) (a : A) (m : M) :
    (cancelScalarExtension K A Q).symm (a ⊗ₜ m) = a ⊗ₜ (1 ⊗ₜ m) :=
  AlgebraTensorModule.cancelBaseChange_symm_tmul R K A a m

end Tower

/-- **Scalar extension of quadratic forms is natural in the algebra**: `Q_B` at the image of `x`
along `φ : A →ₐ[R] B` is the image of `Q_A x`. -/
theorem scalarExtension_rTensor {B : Type*} [CommRing B] [Algebra R B] (Q : QuadraticForm R M)
    (φ : A →ₐ[R] B) (x : A ⊗[R] M) :
    Q.scalarExtension B (φ.toLinearMap.rTensor M x) = φ (Q.scalarExtension A x) := by
  algebraize [φ.toRingHom]
  have h : cancelScalarExtension A B Q (1 ⊗ₜ x) = φ.toLinearMap.rTensor M x := by
    induction x with
    | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy]
    | tmul a m =>
      rw [cancelScalarExtension_tmul, LinearMap.rTensor_tmul, Algebra.smul_def, mul_one]
      -- the algebra structure of `B` over `A` is by definition the one given by `φ`
      rfl
  rw [← h, QuadraticMap.IsometryEquiv.map_app, scalarExtension_one_tmul]
  -- again by definition of the algebra structure
  rfl

section Radical

section GroundRing

variable (A) [FaithfulSMul R A]

/-- Along an injective scalar extension, a ground-ring vector belongs to the radical
exactly when its image does. -/
@[simp]
theorem one_tmul_mem_radical_scalarExtension_iff (Q : QuadraticForm R M) (v : M) :
    (1 : A) ⊗ₜ[R] v ∈ (Q.scalarExtension A).radical ↔ v ∈ Q.radical := by
  have hinj := FaithfulSMul.algebraMap_injective R A
  have hval : Q.scalarExtension A (1 ⊗ₜ v) = 0 ↔ Q v = 0 := by
    rw [scalarExtension_one_tmul, map_eq_zero_iff _ hinj]
  simp only [QuadraticMap.mem_radical_iff]
  refine and_congr hval ⟨fun h ↦ LinearMap.ext fun w ↦ ?_,
    fun h ↦ LinearMap.ext_one_tmul fun w ↦ ?_⟩
  · have he := DFunLike.congr_fun h (1 ⊗ₜ[R] w)
    simpa [Algebra.smul_def, map_eq_zero_iff _ hinj] using he
  · rw [polarBilin_scalarExtension, LinearMap.BilinForm.baseChange_one_tmul_one_tmul,
      h, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

end GroundRing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (A : Type*) [CommRing A] [Algebra K A] [IsReduced A]

/-- If the polar kernel has rank at most one, the quadratic radical commutes with
extension to a reduced algebra over the ground field. -/
theorem radical_scalarExtension_of_rank_ker_le_one (Q : QuadraticForm K V)
    (h : Module.rank K Q.polarBilin.ker ≤ 1) :
    (Q.scalarExtension A).radical = Q.radical.baseChange A := by
  nontriviality A
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.baseChange_le_iff_le_comap.mpr fun v hv ↦
    (Q.one_tmul_mem_radical_scalarExtension_iff A v).mpr hv)
  obtain ⟨v, hv, hspan⟩ := (rank_submodule_le_one_iff _).mp h
  obtain ⟨hxq, hker⟩ := QuadraticMap.mem_radical_iff.mp hx
  have hxker := LinearMap.mem_ker.mpr hker
  rw [polarBilin_scalarExtension, LinearMap.BilinForm.ker_baseChange] at hxker
  have hmem := Submodule.baseChange_mono (A := A) hspan hxker
  rw [Submodule.baseChange_span, Set.image_singleton, TensorProduct.mk_apply] at hmem
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
  by_cases hc : c = 0
  · simp [hc]
  have hq : Q v = 0 := by
    by_contra hq
    have hu := (isUnit_iff_ne_zero.mpr hq).map (algebraMap K A)
    rw [QuadraticMap.map_smul, scalarExtension_one_tmul, smul_eq_mul,
      hu.mul_left_eq_zero] at hxq
    exact hc (eq_zero_of_pow_eq_zero (n := 2) (by simpa [pow_two] using hxq))
  have hv' : v ∈ Q.radical := QuadraticMap.mem_radical_iff.mpr ⟨hq, LinearMap.mem_ker.mp hv⟩
  exact (Q.radical.baseChange A).smul_mem c (Submodule.tmul_mem_baseChange_of_mem _ hv')

/-- Quadratic nondegeneracy is preserved and reflected by extension to any nonzero
reduced algebra over the field. -/
@[simp]
theorem nondegenerate_scalarExtension_iff [Nontrivial A] (Q : QuadraticForm K V) :
    (Q.scalarExtension A).Nondegenerate ↔ Q.Nondegenerate := by
  have hrank : Module.rank A (Q.scalarExtension A).polarBilin.ker ≤ 1 ↔
      Module.rank K Q.polarBilin.ker ≤ 1 := by
    rw [polarBilin_scalarExtension, LinearMap.BilinForm.ker_baseChange,
      Submodule.rank_baseChange_of_isComplemented _ (exists_isCompl _),
      Cardinal.lift_le_one_iff]
  constructor
  · intro h
    refine ⟨(Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_, hrank.mp h.rank_rad_polar_le⟩
    have hz := (Submodule.eq_bot_iff _).mp h.radical_eq_bot _ <|
      (Q.one_tmul_mem_radical_scalarExtension_iff A v).mpr hv
    simpa using hz
  · intro h
    refine ⟨?_, hrank.mpr h.rank_rad_polar_le⟩
    rw [radical_scalarExtension_of_rank_ker_le_one _ _ h.rank_rad_polar_le,
      h.radical_eq_bot, Submodule.baseChange_bot]

end Radical

/-- On a finite free module, scalar extension along an injective map of integral domains
preserves and reflects nondegeneracy of the polar form. In particular, it preserves and
reflects the perfectness of the polar form over any field extension. -/
theorem nondegenerate_polarBilin_scalarExtension_iff [Module.Free R M]
    [Module.Finite R M] [IsDomain A]
    [FaithfulSMul R A] (Q : QuadraticForm R M) :
    (Q.scalarExtension A).polarBilin.Nondegenerate ↔ Q.polarBilin.Nondegenerate := by
  rw [polarBilin_scalarExtension]
  exact LinearMap.BilinForm.nondegenerate_baseChange_iff _ (Module.Free.chooseBasis R M)

end QuadraticForm

namespace QuadraticMap.IsometryEquiv

variable {Q : QuadraticForm R M} {P : QuadraticForm R N}

variable (A) in
/-- Extend an isometry using the tensor product of its underlying equivalence. -/
def scalarExtension (e : Q.IsometryEquiv P) :
    (Q.scalarExtension A).IsometryEquiv (P.scalarExtension A) where
  toLinearEquiv := e.toLinearEquiv.baseChange R A M N
  map_app' x := by
    have h : (P.scalarExtension A).comp
        (e.toLinearEquiv.baseChange R A M N).toLinearMap = Q.scalarExtension A := by
      have he : P.comp e.toLinearEquiv.toLinearMap = Q := QuadraticMap.ext e.map_app
      rw [LinearEquiv.coe_baseChange, ← QuadraticForm.scalarExtension_comp, he]
    -- The inherited toFun field is the function of the base-changed linear equivalence.
    change P.scalarExtension A (e.toLinearEquiv.baseChange R A M N x) = Q.scalarExtension A x
    simpa only [QuadraticMap.comp_apply, LinearEquiv.coe_toLinearMap] using DFunLike.congr_fun h x

/-- The linear equivalence underlying the extended isometry is scalar extension. -/
@[simp]
theorem scalarExtension_toLinearEquiv (e : Q.IsometryEquiv P) :
    (e.scalarExtension A).toLinearEquiv = e.toLinearEquiv.baseChange R A M N := (rfl)

/-- The extended isometry acts on the module factor of a pure tensor. -/
@[simp]
theorem scalarExtension_tmul (e : Q.IsometryEquiv P) (a : A) (m : M) :
    e.scalarExtension A (a ⊗ₜ m) = a ⊗ₜ e m :=
  LinearEquiv.baseChange_tmul R A M N (e := e.toLinearEquiv) a m

/-- Scalar extension preserves the identity isometric equivalence. -/
@[simp]
theorem scalarExtension_refl (Q : QuadraticForm R M) :
    (refl Q).scalarExtension A = refl (Q.scalarExtension A) := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  rw [← coe_toLinearEquiv, ← coe_toLinearEquiv]
  simp only [scalarExtension_toLinearEquiv, refl, ← LinearEquiv.one_eq_refl,
    LinearEquiv.baseChange_one]

/-- Scalar extension commutes with composition of isometric equivalences. -/
@[simp]
theorem scalarExtension_trans {L : Type*} [AddCommGroup L] [Module R L]
    {S : QuadraticForm R L} (e : Q.IsometryEquiv P) (f : P.IsometryEquiv S) :
    (e.trans f).scalarExtension A = (e.scalarExtension A).trans (f.scalarExtension A) := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  rw [← coe_toLinearEquiv, ← coe_toLinearEquiv]
  simp only [scalarExtension_toLinearEquiv, trans, LinearEquiv.baseChange_trans]

/-- Scalar extension commutes with inversion of isometric equivalences. -/
@[simp]
theorem scalarExtension_symm (e : Q.IsometryEquiv P) :
    e.symm.scalarExtension A = (e.scalarExtension A).symm := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  rw [← coe_toLinearEquiv, ← coe_toLinearEquiv]
  simp only [scalarExtension_toLinearEquiv, ← coe_symm_toLinearEquiv, LinearEquiv.baseChange_symm]

/-- The inverse of the extended isometry acts on the module factor of a pure tensor. -/
@[simp]
theorem scalarExtension_symm_tmul (e : Q.IsometryEquiv P) (a : A) (n : N) :
    (e.scalarExtension A).symm (a ⊗ₜ n) = a ⊗ₜ e.symm n := by
  rw [← scalarExtension_symm, scalarExtension_tmul]

end QuadraticMap.IsometryEquiv

variable {Q : QuadraticForm R M} {P : QuadraticForm R N} (A) in
/-- Isometric quadratic forms remain isometric after scalar extension. -/
theorem QuadraticMap.Equivalent.scalarExtension (h : Q.Equivalent P) :
    (Q.scalarExtension A).Equivalent (P.scalarExtension A) :=
  h.elim fun e ↦ ⟨e.scalarExtension A⟩
