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
import TauCeti.LinearAlgebra.QuadraticForm.BaseChange
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.TensorProduct.Range

/-!
# Scalar extension of quadratic forms on projective modules

A projective module need not have a basis, even for a rank-one lattice over a Dedekind
domain. Pulling back along a splitting of a free presentation lets us extend the form
via a bilinear representative on the free module without choosing a basis of the lattice
or dividing by two.

* `QuadraticForm.eq_projectiveBaseChange_iff` characterizes the result independently of
  the splitting by its values on `1 ⊗ₜ m`.
* `QuadraticForm.polarBilin_projectiveBaseChange` identifies the full polar with the
  scalar extension of the original pairing, including in residue characteristic two.
* `QuadraticMap.IsometryEquiv.projectiveBaseChange` transports isometries along the
  same scalar extension.
* `LinearMap.BilinForm.toQuadraticMap_baseChange` relates extension of bilinear forms
  to extension of their quadratic forms.
* `QuadraticForm.nondegenerate_polarBilin_projectiveBaseChange_iff` treats the polar
  on finite free modules along injective maps of domains.
* `QuadraticForm.nondegenerate_projectiveBaseChange_iff` treats quadratic nondegeneracy
  over nonzero reduced algebras over a field.

The construction and scalar laws adapt the free case in
`TauCeti.LinearAlgebra.QuadraticForm.FreeBaseChange` (revision
`c3f54c2e8b4c61f172fb7429e824067a355e3128`).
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

section Projective

variable [Module.Projective R M] [Module.Projective R N]

variable (A) in
/-- Scalar extension of a quadratic form on a projective module
along any commutative `R`-algebra. -/
def projectiveBaseChange (Q : QuadraticForm R M) : QuadraticForm A (A ⊗[R] M) :=
  let s := (Module.projective_def.mp (inferInstance : Module.Projective R M)).choose
  (freeBaseChange A (Q.comp (Finsupp.linearCombination R id))).comp (s.baseChange A)

/-- Evaluate the extended form on a pure tensor. -/
@[simp]
theorem projectiveBaseChange_tmul (Q : QuadraticForm R M) (a : A) (m : M) :
    Q.projectiveBaseChange A (a ⊗ₜ m) = Q m • (a * a) := by
  have hs := (Module.projective_def.mp (inferInstance : Module.Projective R M)).choose_spec
  simp only [projectiveBaseChange, QuadraticMap.comp_apply, LinearMap.baseChange_tmul,
    freeBaseChange_tmul, hs m]

/-- Restriction to the original vectors recovers the original values in the algebra. -/
theorem projectiveBaseChange_one_tmul (Q : QuadraticForm R M) (m : M) :
    Q.projectiveBaseChange A (1 ⊗ₜ m) = algebraMap R A (Q m) := by
  simp [Algebra.smul_def]

/-- The extension is uniquely determined by its values on the original module. -/
theorem eq_projectiveBaseChange_iff {Q : QuadraticForm R M} {P : QuadraticForm A (A ⊗[R] M)} :
    P = Q.projectiveBaseChange A ↔ ∀ m, P (1 ⊗ₜ m) = algebraMap R A (Q m) := by
  constructor
  · rintro rfl
    exact projectiveBaseChange_one_tmul Q
  · exact fun h ↦ baseChange_ext fun m ↦ (h m).trans (projectiveBaseChange_one_tmul Q m).symm

/-- The base change of `Q` takes the value `algebraMap R A (Q (b i))` on the base change of a
basis vector `b i`. -/
theorem projectiveBaseChange_basis_baseChange (Q : QuadraticForm R M) {ι : Type*}
    (b : Module.Basis ι R M) (i : ι) :
    Q.projectiveBaseChange A (b.baseChange A i) = algebraMap R A (Q (b i)) := by
  rw [Module.Basis.baseChange_apply, projectiveBaseChange_one_tmul]

/-- The quadratic form of the base change of a bilinear form `B` on a projective module is the base
change of the quadratic form of `B`. -/
theorem _root_.LinearMap.BilinForm.toQuadraticMap_baseChange
    (B : LinearMap.BilinForm R M) :
    (B.baseChange A).toQuadraticMap = projectiveBaseChange A B.toQuadraticMap :=
  eq_projectiveBaseChange_iff.mpr fun m ↦ by
    rw [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.BilinForm.baseChange_tmul, mul_one,
      Algebra.smul_def, mul_one, LinearMap.BilinMap.toQuadraticMap_apply]

/-- When two is invertible this is Mathlib's scalar extension. -/
theorem projectiveBaseChange_eq_baseChange [Invertible (2 : R)] (Q : QuadraticForm R M) :
    Q.projectiveBaseChange A = Q.baseChange A :=
  (eq_projectiveBaseChange_iff.mpr (baseChange_one_tmul Q)).symm

variable (A) in
/-- Scalar extension preserves the zero form. -/
@[simp]
theorem projectiveBaseChange_zero : (0 : QuadraticForm R M).projectiveBaseChange A = 0 :=
  (eq_projectiveBaseChange_iff.mpr fun m ↦ by simp).symm

/-- Scalar extension preserves pointwise addition of forms. -/
@[simp]
theorem projectiveBaseChange_add (Q P : QuadraticForm R M) :
    (Q + P).projectiveBaseChange A = Q.projectiveBaseChange A + P.projectiveBaseChange A :=
  (eq_projectiveBaseChange_iff.mpr fun m ↦ by
    simp only [add_apply, projectiveBaseChange_one_tmul, map_add]).symm

/-- Scalar extension transports coefficients along the algebra map. -/
@[simp]
theorem projectiveBaseChange_smul (r : R) (Q : QuadraticForm R M) :
    (r • Q).projectiveBaseChange A = algebraMap R A r • Q.projectiveBaseChange A :=
  (eq_projectiveBaseChange_iff.mpr fun m ↦ by
    simp only [smul_apply, projectiveBaseChange_one_tmul, smul_eq_mul, map_mul]).symm

/-- Scalar extension commutes with pullback along a linear map. -/
theorem projectiveBaseChange_comp (Q : QuadraticForm R N) (f : M →ₗ[R] N) :
    projectiveBaseChange A (Q.comp f) = (Q.projectiveBaseChange A).comp (f.baseChange A) := by
  symm
  apply eq_projectiveBaseChange_iff.mpr
  intro m
  simp [Algebra.smul_def]

/-- Taking the full polar pairing commutes with scalar extension. -/
@[simp]
theorem polarBilin_projectiveBaseChange (Q : QuadraticForm R M) :
    (Q.projectiveBaseChange A).polarBilin = LinearMap.BilinForm.baseChange A Q.polarBilin := by
  ext m n
  simp [QuadraticMap.polar, ← tmul_add, Algebra.smul_def]

/-- Polarization after base change, evaluated on pure tensors. -/
@[simp]
theorem polar_projectiveBaseChange_tmul (Q : QuadraticForm R M) (a a' : A) (m m' : M) :
    QuadraticMap.polar (Q.projectiveBaseChange A) (a ⊗ₜ m) (a' ⊗ₜ m') =
      QuadraticMap.polar Q m m' • (a * a') := by
  rw [← QuadraticMap.polarBilin_apply_apply, polarBilin_projectiveBaseChange,
    LinearMap.BilinForm.baseChange_tmul, QuadraticMap.polarBilin_apply_apply]

section Radical

section GroundRing

variable (A) [FaithfulSMul R A]

/-- Along an injective scalar extension, a ground-ring vector belongs to the radical
exactly when its image does. -/
@[simp]
theorem one_tmul_mem_radical_projectiveBaseChange_iff (Q : QuadraticForm R M) (v : M) :
    (1 : A) ⊗ₜ[R] v ∈ (Q.projectiveBaseChange A).radical ↔ v ∈ Q.radical := by
  have hinj := FaithfulSMul.algebraMap_injective R A
  have hval : Q.projectiveBaseChange A (1 ⊗ₜ v) = 0 ↔ Q v = 0 := by
    rw [projectiveBaseChange_one_tmul, map_eq_zero_iff _ hinj]
  simp only [QuadraticMap.mem_radical_iff]
  refine and_congr hval ⟨fun h ↦ LinearMap.ext fun w ↦ ?_, fun h ↦ LinearMap.ext fun x ↦ ?_⟩
  · have he := DFunLike.congr_fun h (1 ⊗ₜ[R] w)
    simpa [Algebra.smul_def, map_eq_zero_iff _ hinj] using he
  · induction x with
    | tmul a w =>
      have hw := DFunLike.congr_fun h w
      simpa using congrArg (fun t : R ↦ t • a) hw
    | add x y hx hy => simp_all

end GroundRing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (A : Type*) [CommRing A] [Algebra K A] [IsReduced A]

/-- If the polar kernel has rank at most one, the quadratic radical commutes with
extension to a reduced algebra over the ground field. -/
theorem radical_projectiveBaseChange_of_rank_ker_le_one (Q : QuadraticForm K V)
    (h : Module.rank K Q.polarBilin.ker ≤ 1) :
    (Q.projectiveBaseChange A).radical = Q.radical.baseChange A := by
  nontriviality A
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.baseChange_le_iff_le_comap.mpr fun v hv ↦
    (Q.one_tmul_mem_radical_projectiveBaseChange_iff A v).mpr hv)
  obtain ⟨v, hv, hspan⟩ := (rank_submodule_le_one_iff _).mp h
  obtain ⟨hxq, hker⟩ := QuadraticMap.mem_radical_iff.mp hx
  have hxker := LinearMap.mem_ker.mpr hker
  rw [polarBilin_projectiveBaseChange, LinearMap.BilinForm.ker_baseChange] at hxker
  have hmem := Submodule.baseChange_mono (A := A) hspan hxker
  rw [Submodule.baseChange_span, Set.image_singleton, TensorProduct.mk_apply] at hmem
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
  by_cases hc : c = 0
  · simp [hc]
  have hq : Q v = 0 := by
    by_contra hq
    have hu := (isUnit_iff_ne_zero.mpr hq).map (algebraMap K A)
    rw [QuadraticMap.map_smul, projectiveBaseChange_one_tmul, smul_eq_mul,
      hu.mul_left_eq_zero] at hxq
    exact hc (eq_zero_of_pow_eq_zero (n := 2) (by simpa [pow_two] using hxq))
  have hv' : v ∈ Q.radical := QuadraticMap.mem_radical_iff.mpr ⟨hq, LinearMap.mem_ker.mp hv⟩
  exact (Q.radical.baseChange A).smul_mem c (Submodule.tmul_mem_baseChange_of_mem _ hv')

/-- Quadratic nondegeneracy is preserved and reflected by extension to any nonzero
reduced algebra over the field. -/
@[simp]
theorem nondegenerate_projectiveBaseChange_iff [Nontrivial A] (Q : QuadraticForm K V) :
    (Q.projectiveBaseChange A).Nondegenerate ↔ Q.Nondegenerate := by
  have hrank : Module.rank A (Q.projectiveBaseChange A).polarBilin.ker ≤ 1 ↔
      Module.rank K Q.polarBilin.ker ≤ 1 := by
    rw [polarBilin_projectiveBaseChange, LinearMap.BilinForm.ker_baseChange,
      Submodule.rank_baseChange_of_isComplemented _ (exists_isCompl _),
      Cardinal.lift_le_one_iff]
  constructor
  · intro h
    refine ⟨(Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_, hrank.mp h.rank_rad_polar_le⟩
    have hz := (Submodule.eq_bot_iff _).mp h.radical_eq_bot _ <|
      (Q.one_tmul_mem_radical_projectiveBaseChange_iff A v).mpr hv
    simpa using hz
  · intro h
    refine ⟨?_, hrank.mpr h.rank_rad_polar_le⟩
    rw [radical_projectiveBaseChange_of_rank_ker_le_one _ _ h.rank_rad_polar_le,
      h.radical_eq_bot, Submodule.baseChange_bot]

end Radical

end Projective

/-- On a finite free module, along an injective map of integral domains, base change preserves
and reflects nondegeneracy of the polar form. In particular, it preserves and reflects the
perfectness of the polar form over any field extension. -/
theorem nondegenerate_polarBilin_projectiveBaseChange_iff [Module.Free R M]
    [Module.Finite R M] [IsDomain A]
    [FaithfulSMul R A] (Q : QuadraticForm R M) :
    (Q.projectiveBaseChange A).polarBilin.Nondegenerate ↔ Q.polarBilin.Nondegenerate := by
  rw [polarBilin_projectiveBaseChange]
  exact LinearMap.BilinForm.nondegenerate_baseChange_iff _ (Module.Free.chooseBasis R M)

end QuadraticForm

variable [Module.Projective R M] [Module.Projective R N]

namespace QuadraticMap.IsometryEquiv

variable {Q : QuadraticForm R M} {P : QuadraticForm R N}

variable (A) in
/-- Extend an isometry using the tensor product of its underlying equivalence. -/
def projectiveBaseChange (e : Q.IsometryEquiv P) :
    (Q.projectiveBaseChange A).IsometryEquiv (P.projectiveBaseChange A) where
  toLinearEquiv := e.toLinearEquiv.baseChange R A M N
  map_app' x := by
    have h : (P.projectiveBaseChange A).comp
        (e.toLinearEquiv.baseChange R A M N).toLinearMap = Q.projectiveBaseChange A := by
      have he : P.comp e.toLinearEquiv.toLinearMap = Q := QuadraticMap.ext e.map_app
      rw [LinearEquiv.coe_baseChange, ← QuadraticForm.projectiveBaseChange_comp, he]
    exact DFunLike.congr_fun h x

/-- The linear equivalence underlying the extended isometry is scalar extension. -/
@[simp]
theorem projectiveBaseChange_toLinearEquiv (e : Q.IsometryEquiv P) :
    (e.projectiveBaseChange A).toLinearEquiv = e.toLinearEquiv.baseChange R A M N := (rfl)

/-- The extended isometry acts on the module factor of a pure tensor. -/
@[simp]
theorem projectiveBaseChange_tmul (e : Q.IsometryEquiv P) (a : A) (m : M) :
    e.projectiveBaseChange A (a ⊗ₜ m) = a ⊗ₜ e m :=
  LinearEquiv.baseChange_tmul R A M N (e := e.toLinearEquiv) a m

end QuadraticMap.IsometryEquiv

variable {Q : QuadraticForm R M} {P : QuadraticForm R N} (A) in
/-- Isometric quadratic forms on projective modules remain isometric after base change. -/
theorem QuadraticMap.Equivalent.projectiveBaseChange (h : Q.Equivalent P) :
    (Q.projectiveBaseChange A).Equivalent (P.projectiveBaseChange A) :=
  h.elim fun e ↦ ⟨e.projectiveBaseChange A⟩
