/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Polar
public import TauCeti.LinearAlgebra.QuadraticForm.Representation
public import TauCeti.LinearAlgebra.QuadraticForm.SpecialOrthogonal.Stabilizer
import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.TensorProduct.Submodule

/-!
# Base change of quadratic forms

This file supplies the functorial API for extending quadratic spaces along a commutative algebra.
The pure-tensor map also restricts to the polar kernel of a vector, so orthogonal parameters can
be extended before passing to quotient spaces. Over a ring in which two is invertible, free
scalar extension commutes with taking the polar orthogonal complement of any submodule
(`QuadraticForm.baseChange_orthogonal`, `QuadraticForm.orthogonalBaseChangeEquiv`) or the range of
any quadratic isometry, not necessarily injective
(`QuadraticMap.Isometry.baseChange_orthogonal_range`,
`QuadraticMap.Isometry.orthogonalRangeBaseChangeEquiv`), and flat scalar extension commutes with
restriction to a submodule (`QuadraticForm.baseChangeRestrict`).
It lifts isometries and isometric equivalences by extending their underlying linear maps, records
the interaction with the additive operations on forms, compares direct and successive extension
through a scalar tower, and proves that, over a ring in which `2` is invertible, nondegenerate
forms remain nondegenerate under any free scalar extension (in particular over a field extension in
characteristic not two), with no finiteness assumption. It also
identifies the base change of a diagonal form (and in particular of a rank-one form
`QuadraticForm.baseChangeLine`) with the diagonal form obtained by mapping its
coefficients into the target algebra, extends orthogonal and special orthogonal automorphisms (and
commutes with `QuadraticMap.Isometry.stabilizerHom`) so a quadratic space's rational symmetries
act on each scalar extension, and shows that extending scalars
carries the reflection in a vector `v` to the reflection in `1 ⊗ₜ v`, so that a reflection
factorization `τ_{v₀} ⋯ τ_{vₙ₋₁}` extends to the factorization `τ_{1 ⊗ v₀} ⋯ τ_{1 ⊗ vₙ₋₁}`. Base
change also distributes over orthogonal sums, so an isometric equivalence with an orthogonal sum
extends to one between the base changes.

These results complement Mathlib's construction `QuadraticForm.baseChange` and its pure-tensor
evaluation theorem.  They allow localizations of a quadratic space to inherit maps, injective
representations, isotropy, and regularity from the original space without choosing bases in each
completion.
-/

public section
noncomputable section

open scoped TensorProduct

universe uR uA uM uN uP

section CommSemiring

/-- Two quadratic isometries out of `A ⊗[R] M` are equal if they agree on every pure tensor
`1 ⊗ₜ[R] x`. -/
theorem QuadraticMap.Isometry.baseChange_ext
    {R : Type uR} {A : Type uA} {M : Type uM} {N : Type uN} {P : Type uP}
    [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module A N]
    [AddCommMonoid P] [Module A P]
    {Q₁ : QuadraticMap A (A ⊗[R] M) P} {Q₂ : QuadraticMap A N P}
    ⦃f g : Q₁ →qᵢ Q₂⦄ (h : ∀ x : M, f (1 ⊗ₜ[R] x) = g (1 ⊗ₜ[R] x)) : f = g := by
  refine ext fun y ↦ TensorProduct.inductionOn y (fun a x ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul, h]
  · simp [hx, hy]

end CommSemiring

section CommRing

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] [Algebra R A]
variable [Invertible (2 : R)]
variable {M : Type uM} {N : Type uN} {P : Type uP}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup P] [Module R P]

variable {Q₁ : QuadraticForm R M} {Q₂ : QuadraticForm R N}
variable {Q₃ : QuadraticForm R P}

/-- Base change of an isometry of quadratic forms.

Unlike `QuadraticMap.Isometry.tmul`, this construction is heterobasic: the original forms are
over `R`, while their base changes are over the possibly different algebra `A`. -/
def QuadraticMap.Isometry.baseChange (f : Q₁ →qᵢ Q₂) (A : Type uA)
    [CommRing A] [Algebra R A] :
    Q₁.baseChange A →qᵢ Q₂.baseChange A where
  toLinearMap := f.toLinearMap.baseChange A
  map_app' x := by
    have h : (Q₂.baseChange A).comp (f.toLinearMap.baseChange A) = Q₁.baseChange A := by
      apply _root_.baseChange_ext
      intro m
      simp
    exact DFunLike.congr_fun h x

/-- On pure tensors, base change of an isometry applies the original isometry to the vector. -/
@[simp]
theorem QuadraticMap.Isometry.baseChange_tmul (f : Q₁ →qᵢ Q₂) (a : A) (m : M) :
    QuadraticMap.Isometry.baseChange f A (a ⊗ₜ m) = a ⊗ₜ f m :=
  LinearMap.baseChange_tmul f.toLinearMap a m

/-- The linear map underlying a base-changed isometry is the base change of the original linear
map. -/
@[simp]
theorem QuadraticMap.Isometry.baseChange_toLinearMap (f : Q₁ →qᵢ Q₂) :
    (QuadraticMap.Isometry.baseChange f A).toLinearMap = f.toLinearMap.baseChange A := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a m
  simp

/-- Base change sends the identity isometry to the identity isometry. -/
@[simp]
theorem QuadraticMap.Isometry.baseChange_id (Q : QuadraticForm R M) :
    QuadraticMap.Isometry.baseChange (QuadraticMap.Isometry.id Q) A =
      QuadraticMap.Isometry.id (Q.baseChange A) := by
  apply QuadraticMap.Isometry.ext
  intro x
  have h : (QuadraticMap.Isometry.baseChange
      (QuadraticMap.Isometry.id Q) A).toLinearMap =
      (QuadraticMap.Isometry.id (Q.baseChange A)).toLinearMap :=
    LinearMap.baseChange_id
  exact DFunLike.congr_fun h x

/-- Base change commutes with composition of isometries. -/
@[simp]
theorem QuadraticMap.Isometry.baseChange_comp (g : Q₂ →qᵢ Q₃) (f : Q₁ →qᵢ Q₂) :
    QuadraticMap.Isometry.baseChange (g.comp f) A =
      (QuadraticMap.Isometry.baseChange g A).comp
        (QuadraticMap.Isometry.baseChange f A) := by
  apply QuadraticMap.Isometry.ext
  intro x
  have h : (QuadraticMap.Isometry.baseChange (g.comp f) A).toLinearMap =
      ((QuadraticMap.Isometry.baseChange g A).comp
        (QuadraticMap.Isometry.baseChange f A)).toLinearMap :=
    LinearMap.baseChange_comp f.toLinearMap g.toLinearMap
  exact DFunLike.congr_fun h x

/-- Base change of an isometric equivalence of quadratic forms. -/
def QuadraticMap.IsometryEquiv.baseChange (f : Q₁.IsometryEquiv Q₂) (A : Type uA)
    [CommRing A] [Algebra R A] : (Q₁.baseChange A).IsometryEquiv (Q₂.baseChange A) where
  toLinearEquiv := f.toLinearEquiv.baseChange R A
  map_app' x := (QuadraticMap.Isometry.baseChange f.toIsometry A).map_app x

/-- On pure tensors, base change of an isometric equivalence applies the original equivalence to
the vector. -/
@[simp]
theorem QuadraticMap.IsometryEquiv.baseChange_tmul
    (f : Q₁.IsometryEquiv Q₂) (a : A) (m : M) :
    QuadraticMap.IsometryEquiv.baseChange f A (a ⊗ₜ m) = a ⊗ₜ f m := by
  exact LinearEquiv.baseChange_tmul R A M N (e := f.toLinearEquiv) a m

/-- The linear equivalence underlying a base-changed isometric equivalence is the base change of
the original linear equivalence. -/
@[simp]
theorem QuadraticMap.IsometryEquiv.baseChange_toLinearEquiv (f : Q₁.IsometryEquiv Q₂) :
    (QuadraticMap.IsometryEquiv.baseChange f A).toLinearEquiv =
      f.toLinearEquiv.baseChange R A := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro a m
  simp

/-- Passing from a base-changed isometric equivalence to an isometry commutes with base change. -/
@[simp]
theorem QuadraticMap.IsometryEquiv.baseChange_toIsometry (f : Q₁.IsometryEquiv Q₂) :
    (QuadraticMap.IsometryEquiv.baseChange f A).toIsometry =
      QuadraticMap.Isometry.baseChange f.toIsometry A := by
  apply QuadraticMap.Isometry.ext
  intro x
  rw [QuadraticMap.IsometryEquiv.toIsometry_apply]
  have hbase : (f.toLinearEquiv.baseChange R A M N).toLinearMap =
      f.toLinearEquiv.toLinearMap.baseChange A :=
    LinearEquiv.coe_baseChange R A M N f.toLinearEquiv
  have h : f.toLinearEquiv.toLinearMap = f.toIsometry.toLinearMap := by
    apply LinearMap.ext
    intro m
    exact (QuadraticMap.IsometryEquiv.toIsometry_apply f m).symm
  have hmaps :
      (QuadraticMap.IsometryEquiv.baseChange f A).toLinearEquiv.toLinearMap =
        (QuadraticMap.Isometry.baseChange f.toIsometry A).toLinearMap := by
    rw [QuadraticMap.IsometryEquiv.baseChange_toLinearEquiv,
      QuadraticMap.Isometry.baseChange_toLinearMap, hbase, h]
  exact DFunLike.congr_fun hmaps x

/-- Base change sends the identity isometric equivalence to the identity equivalence. -/
@[simp]
theorem QuadraticMap.IsometryEquiv.baseChange_refl (Q : QuadraticForm R M) :
    QuadraticMap.IsometryEquiv.baseChange (QuadraticMap.IsometryEquiv.refl Q) A =
      QuadraticMap.IsometryEquiv.refl (Q.baseChange A) := by
  apply DFunLike.ext _ _
  intro x
  have h : (QuadraticMap.IsometryEquiv.baseChange
      (QuadraticMap.IsometryEquiv.refl Q) A).toLinearEquiv.toLinearMap =
      (QuadraticMap.IsometryEquiv.refl (Q.baseChange A)).toLinearEquiv.toLinearMap :=
    LinearMap.baseChange_id
  exact DFunLike.congr_fun h x

/-- Base change commutes with composition of isometric equivalences. -/
@[simp]
theorem QuadraticMap.IsometryEquiv.baseChange_trans
    (f : Q₁.IsometryEquiv Q₂) (g : Q₂.IsometryEquiv Q₃) :
    QuadraticMap.IsometryEquiv.baseChange (f.trans g) A =
      (QuadraticMap.IsometryEquiv.baseChange f A).trans
        (QuadraticMap.IsometryEquiv.baseChange g A) := by
  apply DFunLike.ext _ _
  intro x
  have h : (QuadraticMap.IsometryEquiv.baseChange (f.trans g) A).toLinearEquiv =
      ((QuadraticMap.IsometryEquiv.baseChange f A).trans
        (QuadraticMap.IsometryEquiv.baseChange g A)).toLinearEquiv :=
    LinearEquiv.baseChange_trans R A M N f.toLinearEquiv g.toLinearEquiv
  exact DFunLike.congr_fun h x

/-- Base change commutes with inversion of isometric equivalences. -/
@[simp]
theorem QuadraticMap.IsometryEquiv.baseChange_symm (f : Q₁.IsometryEquiv Q₂) :
    QuadraticMap.IsometryEquiv.baseChange f.symm A =
      (QuadraticMap.IsometryEquiv.baseChange f A).symm := by
  apply DFunLike.ext _ _
  intro x
  have h : (QuadraticMap.IsometryEquiv.baseChange f.symm A).toLinearEquiv =
      ((QuadraticMap.IsometryEquiv.baseChange f A).symm).toLinearEquiv :=
    LinearEquiv.baseChange_symm R A M N f.toLinearEquiv
  exact DFunLike.congr_fun h x

/-- Isometric quadratic forms remain isometric after base change. -/
theorem QuadraticMap.Equivalent.baseChange (h : Q₁.Equivalent Q₂) (A : Type uA)
    [CommRing A] [Algebra R A] : (Q₁.baseChange A).Equivalent (Q₂.baseChange A) :=
  h.elim fun f ↦ ⟨QuadraticMap.IsometryEquiv.baseChange f A⟩

/-- A scalar represented by a quadratic form remains represented after base change. -/
theorem QuadraticMap.Represents.baseChange {Q : QuadraticForm R M} {a : R}
    (h : QuadraticMap.Represents Q a) :
    QuadraticMap.Represents (Q.baseChange A) (algebraMap R A a) := by
  rw [QuadraticMap.represents_iff] at h ⊢
  obtain ⟨v, hv⟩ := h
  exact ⟨1 ⊗ₜ v, by simp [hv, Algebra.smul_def]⟩

namespace QuadraticForm

/-- Extending scalars evaluates a quadratic form at `1 ⊗ₜ v` by applying the algebra map to
its value at `v`. -/
theorem baseChange_one_tmul (Q : QuadraticForm R M) (v : M) :
    Q.baseChange A (1 ⊗ₜ v) = algebraMap R A (Q v) := by
  rw [baseChange_tmul, mul_one, Algebra.smul_def, mul_one]

/-- Extending scalars evaluates a quadratic form at the base change `1 ⊗ₜ b i` of a basis vector
by applying the algebra map to its value at `b i`. -/
theorem baseChange_apply_basis_baseChange (Q : QuadraticForm R M) {ι : Type*}
    (b : Module.Basis ι R M) (i : ι) :
    Q.baseChange A (b.baseChange A i) = algebraMap R A (Q (b i)) := by
  rw [Module.Basis.baseChange_apply, baseChange_one_tmul]

/-- Polarization after base change, evaluated on pure tensors. -/
@[simp]
theorem polar_baseChange_tmul (Q : QuadraticForm R M) (a b : A) (x y : M) :
    QuadraticMap.polar (Q.baseChange A) (a ⊗ₜ x) (b ⊗ₜ y) =
      (QuadraticMap.polar Q x y) • (a * b) := by
  let : Invertible (2 : A) := (Invertible.map (algebraMap R A) 2).copy 2
    (map_ofNat _ _).symm
  rw [← QuadraticMap.polarBilin_apply_apply, polarBilin_baseChange,
    LinearMap.BilinForm.baseChange_tmul, QuadraticMap.polarBilin_apply_apply]

/-- Extending scalars carries a basis orthogonal for a quadratic form to a basis orthogonal for
the extended form. -/
theorem isOrthoᵢ_associated_baseChange [Invertible (2 : A)] {Q : QuadraticForm R M}
    {ι : Type*} {b : Module.Basis ι R M} (hb : (QuadraticMap.associated Q).IsOrthoᵢ b) :
    (QuadraticMap.associated (Q.baseChange A)).IsOrthoᵢ (b.baseChange A) := by
  intro i j hij
  simp only [Function.onFun, associated_baseChange, Module.Basis.baseChange_apply,
    LinearMap.BilinForm.baseChange_tmul, hb hij, zero_smul]

section Diagonal

variable {ι : Type*} [Fintype ι]

/-- The canonical coordinate equivalence identifies the base change of a diagonal quadratic form
with the diagonal form obtained by mapping each coefficient into the target algebra. -/
def baseChangeWeightedSumSquares (w : ι → R) :
    (QuadraticForm.baseChange A
      (QuadraticMap.weightedSumSquares R w)).IsometryEquiv
      (QuadraticMap.weightedSumSquares A fun i => algebraMap R A (w i)) := by
  classical
  refine
    { toLinearEquiv := TensorProduct.piScalarRight R A A ι
      map_app' := fun x => ?_ }
  have h :
      (QuadraticMap.weightedSumSquares A fun i => algebraMap R A (w i)).comp
          (TensorProduct.piScalarRight R A A ι).toLinearMap =
        QuadraticForm.baseChange A (QuadraticMap.weightedSumSquares R w) := by
    apply baseChange_ext
    intro x
    simp only [QuadraticMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
      baseChange_tmul, mul_one]
    simp [QuadraticMap.weightedSumSquares_apply, Algebra.smul_def]
  exact DFunLike.congr_fun h x

/-- The underlying linear equivalence for diagonal base change is the canonical distribution of
tensor product over the finite coordinate space. -/
@[simp]
theorem baseChangeWeightedSumSquares_apply (w : ι → R) (x : A ⊗[R] (ι → R)) :
    baseChangeWeightedSumSquares (A := A) w x =
      TensorProduct.piScalarRightHom R A A ι x := by
  classical
  rfl

end Diagonal

/-- Base change carries a rank-one diagonal form `c • sq` to `algebraMap R A c • sq`. -/
def baseChangeLine (c : R) (A : Type uA) [CommRing A] [Algebra R A] :
    (QuadraticForm.baseChange A (c • (QuadraticMap.sq : QuadraticForm R R))).IsometryEquiv
      (algebraMap R A c • (QuadraticMap.sq : QuadraticForm A A)) where
  toLinearEquiv := TensorProduct.AlgebraTensorModule.rid R A A
  map_app' x := by
    have h : (algebraMap R A c • (QuadraticMap.sq : QuadraticForm A A)).comp
          (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap =
        QuadraticForm.baseChange A (c • (QuadraticMap.sq : QuadraticForm R R)) := by
      apply baseChange_ext
      intro r
      simp [TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def]
    exact DFunLike.congr_fun h x

/-- On pure tensors, `baseChangeLine` scales the algebra element by the base scalar. -/
@[simp]
theorem baseChangeLine_tmul (c : R) (A : Type uA) [CommRing A] [Algebra R A] (a : A) (r : R) :
    baseChangeLine c A (a ⊗ₜ r) = r • a :=
  TensorProduct.AlgebraTensorModule.rid_tmul A r a

/-- The canonical equivalence distributing tensor product over a product identifies the base
change of an orthogonal sum with the orthogonal sum of the base changes. -/
def baseChangeProd (Q : QuadraticForm R M) (Q' : QuadraticForm R N) :
    (QuadraticForm.baseChange A (Q.prod Q')).IsometryEquiv
      ((Q.baseChange A).prod (Q'.baseChange A)) where
  toLinearEquiv := TensorProduct.prodRight R A A M N
  map_app' x := by
    have h : ((Q.baseChange A).prod (Q'.baseChange A)).comp
        (TensorProduct.prodRight R A A M N).toLinearMap =
          QuadraticForm.baseChange A (Q.prod Q') := by
      apply baseChange_ext
      intro m
      simp [Algebra.smul_def]
    exact DFunLike.congr_fun h x

/-- On pure tensors, the equivalence identifying base change with an orthogonal sum separates the
two components. -/
@[simp]
theorem baseChangeProd_tmul (Q : QuadraticForm R M)
    (Q' : QuadraticForm R N) (a : A) (m : M × N) :
    baseChangeProd (A := A) Q Q' (a ⊗ₜ m) = (a ⊗ₜ m.1, a ⊗ₜ m.2) :=
  TensorProduct.prodRight_tmul R A A M N a m

/-- The inverse equivalence identifying an orthogonal sum with a base change combines a pair of
pure tensors with the same scalar into a pure tensor of the paired vectors. -/
@[simp]
theorem baseChangeProd_symm_tmul (Q : QuadraticForm R M)
    (Q' : QuadraticForm R N) (a : A) (m : M) (n : N) :
    (baseChangeProd (A := A) Q Q').symm (a ⊗ₜ m, a ⊗ₜ n) = a ⊗ₜ (m, n) :=
  TensorProduct.prodRight_symm_tmul R A A M N a m n

/-- For a flat scalar extension, extending scalars of a restricted quadratic form identifies
with restricting the extended quadratic form to the extended submodule. -/
def baseChangeRestrict (Q : QuadraticForm R M) (A : Type uA) [CommRing A] [Algebra R A]
    [Module.Flat R A] (S : Submodule R M) :
    (QuadraticForm.baseChange A (Q.restrict S)).IsometryEquiv
      ((Q.baseChange A).restrict (S.baseChange A)) where
  toLinearEquiv := Submodule.toBaseChange.toLinearEquiv A S
  map_app' x := by
    have h : ((Q.baseChange A).restrict (S.baseChange A)).comp
          (Submodule.toBaseChange.toLinearEquiv A S).toLinearMap =
        QuadraticForm.baseChange A (Q.restrict S) := by
      apply baseChange_ext
      intro s
      simp
    exact DFunLike.congr_fun h x

/-- On pure tensors, `baseChangeRestrict` maps `a ⊗ₜ s` to the element of `S.baseChange A` with
ambient vector `a ⊗ₜ (s : M)`. -/
@[simp]
theorem coe_baseChangeRestrict_tmul (Q : QuadraticForm R M) (A : Type uA) [CommRing A]
    [Algebra R A] [Module.Flat R A] (S : Submodule R M) (a : A) (s : S) :
    (Q.baseChangeRestrict A S (a ⊗ₜ s) : A ⊗[R] M) = a ⊗ₜ (s : M) :=
  Submodule.coe_toBaseChange_tmul A S a s

end QuadraticForm

/-- An isometric equivalence of `Q₃` with an orthogonal sum `Q₁.prod Q₂` extends to an isometric
equivalence of the base change of `Q₃` with the orthogonal sum of the base changes: the base
change of the equivalence, followed by `QuadraticForm.baseChangeProd`. -/
def QuadraticMap.IsometryEquiv.baseChangeProd (f : Q₃.IsometryEquiv (Q₁.prod Q₂))
    (A : Type uA) [CommRing A] [Algebra R A] :
    (Q₃.baseChange A).IsometryEquiv ((Q₁.baseChange A).prod (Q₂.baseChange A)) :=
  (f.baseChange A).trans (QuadraticForm.baseChangeProd Q₁ Q₂)

/-- On pure tensors, the base change of an isometric equivalence with an orthogonal sum applies
the equivalence and separates the two components. -/
@[simp]
theorem QuadraticMap.IsometryEquiv.baseChangeProd_tmul
    (f : Q₃.IsometryEquiv (Q₁.prod Q₂)) (a : A) (x : P) :
    f.baseChangeProd A (a ⊗ₜ x) = (a ⊗ₜ (f x).1, a ⊗ₜ (f x).2) := by
  simp [QuadraticMap.IsometryEquiv.baseChangeProd, ← QuadraticMap.IsometryEquiv.coe_toLinearEquiv]

namespace QuadraticForm

/-- Base change sends the zero quadratic form to the zero quadratic form. -/
@[simp]
theorem baseChange_zero : (0 : QuadraticForm R M).baseChange A = 0 := by
  apply baseChange_ext
  simp

/-- Base change commutes with addition of quadratic forms. -/
@[simp]
theorem baseChange_add (Q Q' : QuadraticForm R M) :
    (Q + Q').baseChange A = Q.baseChange A + Q'.baseChange A := by
  apply baseChange_ext
  simp [Algebra.smul_def]

/-- Base change commutes with negation of quadratic forms. -/
@[simp]
theorem baseChange_neg (Q : QuadraticForm R M) :
    (-Q).baseChange A = -(Q.baseChange A) := by
  apply baseChange_ext
  simp

/-- Base change commutes with subtraction of quadratic forms. -/
@[simp]
theorem baseChange_sub (Q Q' : QuadraticForm R M) :
    (Q - Q').baseChange A = Q.baseChange A - Q'.baseChange A := by
  apply baseChange_ext
  simp [Algebra.smul_def]

/-- Scaling before base change agrees with scaling by the image of the scalar afterward. -/
@[simp]
theorem baseChange_smul (r : R) (Q : QuadraticForm R M) :
    (r • Q).baseChange A = algebraMap R A r • Q.baseChange A := by
  apply baseChange_ext
  simp [Algebra.smul_def, mul_comm]

/-- A quadratic form vanishes after a faithful scalar extension exactly when it vanishes.
This is the quadratic-form analogue of Mathlib's
`LinearMap.BilinForm.baseChange_eq_zero_iff`. -/
@[simp]
theorem baseChange_eq_zero_iff [FaithfulSMul R A] {Q : QuadraticForm R M} :
    Q.baseChange A = 0 ↔ Q = 0 := by
  refine ⟨fun h ↦ QuadraticMap.ext fun x ↦ ?_, fun h ↦ h ▸ baseChange_zero⟩
  have hx := congrArg (fun F : QuadraticForm A (A ⊗[R] M) ↦ F (1 ⊗ₜ x)) h
  simp only [baseChange_tmul, mul_one, zero_apply, Algebra.smul_def] at hx
  exact FaithfulSMul.algebraMap_injective R A (hx.trans (map_zero _).symm)

/-- Isotropy is preserved by a faithful scalar extension when the underlying module is flat. -/
theorem not_anisotropic_baseChange [FaithfulSMul R A] [Module.Flat R M]
    {Q : QuadraticForm R M} (hQ : ¬ Q.Anisotropic) :
    ¬ (Q.baseChange A).Anisotropic := by
  rw [QuadraticMap.not_anisotropic_iff_exists] at hQ ⊢
  obtain ⟨x, hx, hQx⟩ := hQ
  refine ⟨1 ⊗ₜ x, ?_, by simp [hQx]⟩
  intro hzero
  apply hx
  apply Module.Flat.tensorProduct_mk_injective R M A
  simpa using hzero

/-- A quadratic form taking a unit value still takes a unit value after base change. -/
theorem exists_isUnit_baseChange {Q : QuadraticForm R M} (hQ : ∃ v, IsUnit (Q v)) :
    ∃ v, IsUnit (Q.baseChange A v) :=
  hQ.imp' (1 ⊗ₜ ·) fun _ hv ↦ by
    simpa [baseChange_tmul, Algebra.smul_def] using hv.map (algebraMap R A)

/-- Over a ring in which `2` is invertible, a nondegenerate quadratic form stays nondegenerate
after any free scalar extension, with no finiteness assumption on the module; in particular after
any extension of a base field of characteristic not two. -/
theorem Nondegenerate.baseChange [Module.Free R A] {Q : QuadraticForm R M}
    (hQ : Q.Nondegenerate) : (Q.baseChange A).Nondegenerate := by
  let : Invertible (2 : A) :=
    (Invertible.map (algebraMap R A) 2).copy 2 (map_ofNat _ _).symm
  rw [← QuadraticMap.nondegenerate_associated_iff, associated_baseChange]
  exact LinearMap.BilinForm.Nondegenerate.baseChange A
    (QuadraticMap.nondegenerate_associated_iff.mpr hQ)

/-- Extending scalars along a free algebra commutes with taking the polar orthogonal complement of
any submodule, with no finiteness or nondegeneracy assumptions. -/
theorem baseChange_orthogonal (Q : QuadraticForm R M) (A : Type uA) [CommRing A] [Algebra R A]
    [Module.Free R A] (S : Submodule R M) :
    (LinearMap.BilinForm.orthogonal Q.polarBilin S).baseChange A =
      LinearMap.BilinForm.orthogonal (Q.baseChange A).polarBilin (S.baseChange A) := by
  let : Invertible (2 : A) :=
    (Invertible.map (algebraMap R A) 2).copy 2 (map_ofNat _ _).symm
  rw [polarBilin_baseChange, LinearMap.BilinForm.baseChange_orthogonal]

/-- Extending scalars along a free algebra identifies the base change of a restricted orthogonal
complement with the orthogonal complement of the base-changed submodule inside the base-changed
quadratic form. -/
def orthogonalBaseChangeEquiv (Q : QuadraticForm R M) (A : Type uA) [CommRing A] [Algebra R A]
    [Module.Free R A] (S : Submodule R M) :
    (QuadraticForm.baseChange A
        (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin S))).IsometryEquiv
      ((Q.baseChange A).restrict
        (LinearMap.BilinForm.orthogonal (Q.baseChange A).polarBilin (S.baseChange A))) :=
  (Q.baseChangeRestrict A _).trans
    (QuadraticMap.IsometryEquiv.restrictOfEq (Q.baseChange A) (Q.baseChange_orthogonal A S))

/-- On pure tensors, `orthogonalBaseChangeEquiv` preserves the ambient pure tensor. -/
@[simp]
theorem coe_orthogonalBaseChangeEquiv_tmul (Q : QuadraticForm R M) (A : Type uA) [CommRing A]
    [Algebra R A] [Module.Free R A] (S : Submodule R M) (a : A)
    (u : LinearMap.BilinForm.orthogonal Q.polarBilin S) :
    ((Q.orthogonalBaseChangeEquiv A S (a ⊗ₜ u) : _) : A ⊗[R] M) = a ⊗ₜ (u : M) := by
  simp [orthogonalBaseChangeEquiv]

end QuadraticForm

/-- Extending scalars along a free algebra commutes with taking the polar orthogonal complement of
the range of any quadratic isometry, with no finiteness, nondegeneracy, or injectivity
assumptions. -/
theorem _root_.QuadraticMap.Isometry.baseChange_orthogonal_range
    {Q₁ : QuadraticForm R M} {Q₂ : QuadraticForm R N} (f : Q₁ →qᵢ Q₂)
    (A : Type uA) [CommRing A] [Algebra R A] [Module.Free R A] :
    (LinearMap.BilinForm.orthogonal Q₂.polarBilin (LinearMap.range f.toLinearMap)).baseChange A =
      LinearMap.BilinForm.orthogonal (Q₂.baseChange A).polarBilin
        (LinearMap.range (f.baseChange A).toLinearMap) := by
  rw [QuadraticForm.baseChange_orthogonal, LinearMap.baseChange_range,
    ← QuadraticMap.Isometry.baseChange_toLinearMap]

/-- Extending scalars along a free algebra identifies the base change of `Q₂|_{(range f)^⊥}`
with `(Q₂.baseChange A)|_{(range (f.baseChange A))^⊥}`. -/
def _root_.QuadraticMap.Isometry.orthogonalRangeBaseChangeEquiv
    {Q₁ : QuadraticForm R M} {Q₂ : QuadraticForm R N} (f : Q₁ →qᵢ Q₂)
    (A : Type uA) [CommRing A] [Algebra R A] [Module.Free R A] :
    (QuadraticForm.baseChange A
        (Q₂.restrict (LinearMap.BilinForm.orthogonal Q₂.polarBilin
          (LinearMap.range f.toLinearMap)))).IsometryEquiv
      ((Q₂.baseChange A).restrict
        (LinearMap.BilinForm.orthogonal (Q₂.baseChange A).polarBilin
          (LinearMap.range (f.baseChange A).toLinearMap))) :=
  (Q₂.orthogonalBaseChangeEquiv A (LinearMap.range f.toLinearMap)).trans
    (QuadraticMap.IsometryEquiv.restrictOfEq (Q₂.baseChange A) (by
      rw [LinearMap.baseChange_range, ← QuadraticMap.Isometry.baseChange_toLinearMap]))

/-- On pure tensors, `orthogonalRangeBaseChangeEquiv` preserves the ambient pure tensor. -/
@[simp]
theorem _root_.QuadraticMap.Isometry.coe_orthogonalRangeBaseChangeEquiv_tmul
    {Q₁ : QuadraticForm R M} {Q₂ : QuadraticForm R N} (f : Q₁ →qᵢ Q₂)
    (A : Type uA) [CommRing A] [Algebra R A] [Module.Free R A] (a : A)
    (u : LinearMap.BilinForm.orthogonal Q₂.polarBilin (LinearMap.range f.toLinearMap)) :
    ((f.orthogonalRangeBaseChangeEquiv A (a ⊗ₜ u) : _) : A ⊗[R] N) = a ⊗ₜ (u : N) := by
  simp [QuadraticMap.Isometry.orthogonalRangeBaseChangeEquiv]

/-- Representation of one quadratic form by another is preserved by flat base change. -/
theorem QuadraticMap.IsRepresentedBy.baseChange [Module.Flat R A]
    {Q : QuadraticForm R M} {Q' : QuadraticForm R N}
    (h : Q.IsRepresentedBy Q') :
    (Q.baseChange A).IsRepresentedBy (Q'.baseChange A) := by
  rw [QuadraticMap.isRepresentedBy_iff] at h ⊢
  obtain ⟨f, hf, hQ⟩ := h
  let g : Q →qᵢ Q' := ⟨f, hQ⟩
  refine ⟨(g.baseChange A).toLinearMap, ?_, g.baseChange A |>.map_app⟩
  have hinjective : Function.Injective (f.lTensor A) :=
    Module.Flat.lTensor_preserves_injective_linearMap f hf
  intro x y hxy
  apply hinjective
  simpa only [QuadraticMap.Isometry.baseChange_toLinearMap,
    LinearMap.baseChange_eq_lTensor] using hxy

section OrthogonalGroup

open TauCeti.QuadraticMap

/-! ### Orthogonal groups -/

/-- Extending scalars carries an orthogonal automorphism of `Q` to an orthogonal automorphism of
`Q.baseChange A`.  Over a field extension this is the map that compares the rational and local
orthogonal groups. -/
noncomputable def TauCeti.QuadraticMap.orthogonalGroupBaseChange (Q : QuadraticForm R M) :
    orthogonalGroup Q →* orthogonalGroup (Q.baseChange A) where
  toFun g := ⟨LinearEquiv.baseChange R A M M (g : M ≃ₗ[R] M), by
    apply mem_orthogonalGroup_iff.mpr
    intro x
    let e := (orthogonalGroupEquivIsometryEquiv Q g).toIsometry
    have he : e.toLinearMap = (g : M ≃ₗ[R] M).toLinearMap := by
      ext m
      exact congrFun (coe_orthogonalGroupEquivIsometryEquiv Q g) m
    -- The target is written through a linear equivalence, while the isometry base-change API is
    -- stated through its underlying linear map.
    change (Q.baseChange A) (((g : M ≃ₗ[R] M).toLinearMap.baseChange A) x) = (Q.baseChange A) x
    rw [← he, ← QuadraticMap.Isometry.baseChange_toLinearMap]
    exact (QuadraticMap.Isometry.baseChange e A).map_app x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp [LinearEquiv.baseChange_mul])

/-- The linear equivalence underlying an orthogonal automorphism after scalar extension is the
base change of its original linear equivalence. -/
theorem TauCeti.QuadraticMap.coe_orthogonalGroupBaseChange (Q : QuadraticForm R M)
    (g : orthogonalGroup Q) :
    (orthogonalGroupBaseChange (A := A) Q g :
      A ⊗[R] M ≃ₗ[A] A ⊗[R] M) = LinearEquiv.baseChange R A M M (g : M ≃ₗ[R] M) := by
  rfl

/-- The identification of quadratic and polar-bilinear orthogonal groups commutes with scalar
extension. The equality is stated on the underlying linear equivalences because
`QuadraticForm.polarBilin_baseChange` identifies the two target bilinear forms propositionally. -/
theorem TauCeti.QuadraticMap.coe_orthogonalGroupEquivIsometryGroupPolarBilin_baseChange
    (Q : QuadraticForm R M) (g : orthogonalGroup Q) :
    letI : Invertible (2 : A) :=
      (Invertible.map (algebraMap R A) 2).copy 2 (map_ofNat _ _).symm
    (orthogonalGroupEquivIsometryGroupPolarBilin (Q.baseChange A)
        ((isUnit_of_invertible (2 : A)).isSMulRegular A)
        (orthogonalGroupBaseChange (A := A) Q g) : A ⊗[R] M ≃ₗ[A] A ⊗[R] M) =
      (LinearMap.BilinForm.isometryGroupBaseChange A Q.polarBilin
        (orthogonalGroupEquivIsometryGroupPolarBilin Q
          ((isUnit_of_invertible (2 : R)).isSMulRegular R) g) :
            A ⊗[R] M ≃ₗ[A] A ⊗[R] M) := by
  rw [coe_orthogonalGroupEquivIsometryGroupPolarBilin_apply, coe_orthogonalGroupBaseChange,
    LinearMap.BilinForm.coe_isometryGroupBaseChange,
    coe_orthogonalGroupEquivIsometryGroupPolarBilin_apply]

/-- The matrix of a scalar-extended orthogonal automorphism in a base-changed basis is obtained
by applying the algebra map to each entry. -/
@[simp]
theorem TauCeti.QuadraticMap.toMatrix_orthogonalGroupBaseChange {ι : Type*} [Fintype ι]
    [DecidableEq ι] (Q : QuadraticForm R M) (b : Module.Basis ι R M) (g : orthogonalGroup Q) :
    LinearMap.toMatrix (b.baseChange A) (b.baseChange A)
      (orthogonalGroupBaseChange (A := A) Q g : A ⊗[R] M ≃ₗ[A] A ⊗[R] M).toLinearMap =
      (LinearMap.toMatrix b b (g : M ≃ₗ[R] M).toLinearMap).map (algebraMap R A) := by
  rw [coe_orthogonalGroupBaseChange, LinearEquiv.coe_baseChange]
  exact b.toMatrix_baseChange_baseChange b _

/-- On a pure tensor, base change of an orthogonal automorphism applies the automorphism to the
second tensor factor. -/
@[simp]
theorem TauCeti.QuadraticMap.orthogonalGroupBaseChange_apply_tmul (Q : QuadraticForm R M)
    (g : orthogonalGroup Q) (a : A) (m : M) :
    ((orthogonalGroupBaseChange (A := A) Q g : A ⊗[R] M ≃ₗ[A] A ⊗[R] M) (a ⊗ₜ m)) =
      a ⊗ₜ (g : M ≃ₗ[R] M) m := by
  rw [coe_orthogonalGroupBaseChange]
  exact LinearEquiv.baseChange_tmul R A M M a m

/-- Scalar extension commutes with transport of orthogonal automorphisms along an isometry. -/
@[simp]
theorem QuadraticMap.IsometryEquiv.orthogonalGroupBaseChange_congr
    {Q : QuadraticForm R M}
    {N : Type*} [AddCommGroup N] [Module R N] {Q' : QuadraticForm R N}
    (e : Q.IsometryEquiv Q') (g : orthogonalGroup Q) :
    orthogonalGroupBaseChange (A := A) Q' (e.orthogonalGroupCongr g) =
      (e.baseChange A).orthogonalGroupCongr (orthogonalGroupBaseChange (A := A) Q g) := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro a m
  simp only [LinearEquiv.coe_coe, orthogonalGroupBaseChange_apply_tmul,
    QuadraticMap.IsometryEquiv.coe_orthogonalGroupCongr_apply]
  rw [← e.baseChange_symm (A := A)]
  simp only [QuadraticMap.IsometryEquiv.baseChange_tmul,
    orthogonalGroupBaseChange_apply_tmul]

/-- The determinant of a base-changed orthogonal automorphism is the image of its original
determinant. -/
@[simp]
theorem TauCeti.QuadraticMap.det_orthogonalGroupBaseChange [Module.Free R M] [Module.Finite R M]
    (Q : QuadraticForm R M) (g : orthogonalGroup Q) :
    LinearEquiv.det (orthogonalGroupBaseChange (A := A) Q g :
      A ⊗[R] M ≃ₗ[A] A ⊗[R] M) = (LinearEquiv.det (g : M ≃ₗ[R] M)).map (algebraMap R A) := by
  rw [coe_orthogonalGroupBaseChange, LinearEquiv.det_baseChange]

/-- Scalar extension of orthogonal automorphisms is injective whenever the extension is faithful
and the original module is flat.  In particular, this applies to extensions of fields. -/
theorem TauCeti.QuadraticMap.orthogonalGroupBaseChange_injective [FaithfulSMul R A]
    [Module.Flat R M] (Q : QuadraticForm R M) :
    Function.Injective (orthogonalGroupBaseChange (A := A) Q) := by
  intro g h hgh
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.baseChangeHom_injective (R := R) (S := A) (M := M) (N := M)
  simpa only [LinearMap.baseChangeHom_apply, coe_orthogonalGroupBaseChange,
    LinearEquiv.coe_baseChange] using
    congrArg LinearEquiv.toLinearMap (congrArg Subtype.val hgh)

/-- Base change preserves the determinant-one condition, giving the corresponding map on special
orthogonal groups. -/
noncomputable def TauCeti.QuadraticMap.specialOrthogonalGroupBaseChange [Module.Free R M]
    [Module.Finite R M] (Q : QuadraticForm R M) :
    specialOrthogonalGroup Q →* specialOrthogonalGroup (Q.baseChange A) where
  toFun g := ⟨orthogonalGroupBaseChange (A := A) Q
      ⟨g, specialOrthogonalGroup_le_orthogonalGroup Q g.property⟩, by
    apply mem_specialOrthogonalGroup_iff.mpr
    refine ⟨(orthogonalGroupBaseChange (A := A) Q
      ⟨g, specialOrthogonalGroup_le_orthogonalGroup Q g.property⟩).property, ?_⟩
    rw [det_orthogonalGroupBaseChange, det_coe_specialOrthogonalGroup, map_one]⟩
  map_one' := Subtype.ext (by simp [orthogonalGroupBaseChange])
  map_mul' g h := Subtype.ext (by simp [orthogonalGroupBaseChange, LinearEquiv.baseChange_mul])

/-- The linear equivalence underlying a base-changed special orthogonal automorphism is the base
change of its underlying linear equivalence. -/
theorem TauCeti.QuadraticMap.coe_specialOrthogonalGroupBaseChange [Module.Free R M]
    [Module.Finite R M] (Q : QuadraticForm R M) (g : specialOrthogonalGroup Q) :
    (specialOrthogonalGroupBaseChange (A := A) Q g :
      A ⊗[R] M ≃ₗ[A] A ⊗[R] M) = LinearEquiv.baseChange R A M M (g : M ≃ₗ[R] M) := by
  rfl

/-- The special-orthogonal base-change map is the orthogonal base-change map restricted to the
determinant-one subgroup. -/
theorem TauCeti.QuadraticMap.specialOrthogonalGroupBaseChange_to_orthogonalGroup [Module.Free R M]
    [Module.Finite R M] (Q : QuadraticForm R M) (g : specialOrthogonalGroup Q) :
    Subgroup.inclusion (specialOrthogonalGroup_le_orthogonalGroup (Q.baseChange A))
        (specialOrthogonalGroupBaseChange (A := A) Q g) =
      orthogonalGroupBaseChange (A := A) Q
        (Subgroup.inclusion (specialOrthogonalGroup_le_orthogonalGroup Q) g) := by
  rfl

/-- Base change commutes with the inclusion `SO(Q) →* O(Q)`. -/
@[simp]
theorem TauCeti.QuadraticMap.specialOrthogonalToOrthogonal_specialOrthogonalGroupBaseChange
    [Module.Free R M] [Module.Finite R M] (Q : QuadraticForm R M) (g : specialOrthogonalGroup Q) :
    QuadraticMap.specialOrthogonalToOrthogonal (Q.baseChange A)
        (specialOrthogonalGroupBaseChange (A := A) Q g) =
      orthogonalGroupBaseChange (A := A) Q
        (QuadraticMap.specialOrthogonalToOrthogonal Q g) := by
  apply Subtype.ext
  rw [QuadraticMap.coe_specialOrthogonalToOrthogonal, coe_orthogonalGroupBaseChange,
    coe_specialOrthogonalGroupBaseChange, QuadraticMap.coe_specialOrthogonalToOrthogonal]

/-- On pure tensors, base change of a special orthogonal automorphism acts on the second factor. -/
@[simp]
theorem TauCeti.QuadraticMap.specialOrthogonalGroupBaseChange_apply_tmul [Module.Free R M]
    [Module.Finite R M] (Q : QuadraticForm R M) (g : specialOrthogonalGroup Q) (a : A) (m : M) :
    ((specialOrthogonalGroupBaseChange (A := A) Q g : A ⊗[R] M ≃ₗ[A] A ⊗[R] M) (a ⊗ₜ m)) =
      a ⊗ₜ (g : M ≃ₗ[R] M) m := by
  rw [coe_specialOrthogonalGroupBaseChange]
  exact LinearEquiv.baseChange_tmul R A M M a m

/-- Scalar extension commutes with isometric transport on the special orthogonal group. -/
@[simp]
theorem QuadraticMap.IsometryEquiv.specialOrthogonalGroupBaseChange_congr
    [Module.Free R M] [Module.Finite R M]
    {Q : QuadraticForm R M} {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Free R N] [Module.Finite R N]
    {Q' : QuadraticForm R N} (e : Q.IsometryEquiv Q') (g : specialOrthogonalGroup Q) :
    specialOrthogonalGroupBaseChange (A := A) Q' (e.specialOrthogonalGroupCongr g) =
      (e.baseChange A).specialOrthogonalGroupCongr
        (specialOrthogonalGroupBaseChange (A := A) Q g) := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro a m
  simp only [LinearEquiv.coe_coe, specialOrthogonalGroupBaseChange_apply_tmul,
    QuadraticMap.IsometryEquiv.coe_specialOrthogonalGroupCongr_apply]
  rw [← e.baseChange_symm (A := A)]
  simp only [QuadraticMap.IsometryEquiv.baseChange_tmul,
    specialOrthogonalGroupBaseChange_apply_tmul]

/-- Scalar extension of special orthogonal automorphisms is injective whenever the extension is
faithful and the original module is flat. -/
theorem TauCeti.QuadraticMap.specialOrthogonalGroupBaseChange_injective [FaithfulSMul R A]
    [Module.Free R M] [Module.Finite R M] (Q : QuadraticForm R M) :
    Function.Injective (specialOrthogonalGroupBaseChange (A := A) Q) := by
  intro g h hgh
  have hO : Subgroup.inclusion (specialOrthogonalGroup_le_orthogonalGroup Q) g =
      Subgroup.inclusion (specialOrthogonalGroup_le_orthogonalGroup Q) h :=
    orthogonalGroupBaseChange_injective (A := A) Q <| by
      calc
        orthogonalGroupBaseChange (A := A) Q
            (Subgroup.inclusion (specialOrthogonalGroup_le_orthogonalGroup Q) g) =
            Subgroup.inclusion (specialOrthogonalGroup_le_orthogonalGroup (Q.baseChange A))
              (specialOrthogonalGroupBaseChange (A := A) Q g) :=
          (specialOrthogonalGroupBaseChange_to_orthogonalGroup (A := A) Q g).symm
        _ = Subgroup.inclusion (specialOrthogonalGroup_le_orthogonalGroup (Q.baseChange A))
              (specialOrthogonalGroupBaseChange (A := A) Q h) :=
          congrArg (Subgroup.inclusion
            (specialOrthogonalGroup_le_orthogonalGroup (Q.baseChange A))) hgh
        _ = orthogonalGroupBaseChange (A := A) Q
            (Subgroup.inclusion (specialOrthogonalGroup_le_orthogonalGroup Q) h) :=
          specialOrthogonalGroupBaseChange_to_orthogonalGroup (A := A) Q h
  apply Subtype.ext
  exact congrArg (fun x : orthogonalGroup Q => (x : M ≃ₗ[R] M)) hO

/-- If `Q v` is invertible, then so is the value `algebraMap R A (Q v)` of `Q.baseChange A` at
`1 ⊗ₜ v`. -/
instance TauCeti.QuadraticMap.invertibleBaseChangeOneTmul (Q : QuadraticForm R M) (v : M)
    [Invertible (Q v)] :
    Invertible (Q.baseChange A (1 ⊗ₜ v)) :=
  (Invertible.map (algebraMap R A) (Q v)).copy _ (by
    rw [Q.baseChange_one_tmul])

/-- Extending scalars carries the reflection in `v` to the reflection in `1 ⊗ₜ v`: the base change
of `τ_v` is `τ_{1 ⊗ v}` for `Q.baseChange A`. -/
theorem TauCeti.QuadraticMap.reflection_baseChange (Q : QuadraticForm R M) (v : M)
    [Invertible (Q v)] [Invertible (Q.baseChange A (1 ⊗ₜ v))] :
    reflection (Q.baseChange A) (1 ⊗ₜ v) = LinearEquiv.baseChange R A M M (reflection Q v) := by
  have hinv : ⅟(Q.baseChange A (1 ⊗ₜ v)) = algebraMap R A ⅟(Q v) :=
    invOf_eq_left_inv (by
      rw [Q.baseChange_one_tmul, ← map_mul,
        invOf_mul_self, map_one])
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    rw [reflection_apply, LinearEquiv.baseChange_tmul, reflection_apply, hinv,
      QuadraticForm.polar_baseChange_tmul]
    simp [TensorProduct.tmul_sub, TensorProduct.smul_tmul', Algebra.smul_def, mul_assoc]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Extending scalars carries the orthogonal reflection in `v` to the orthogonal reflection in
`1 ⊗ₜ v`, as elements of the orthogonal group of `Q.baseChange A`. -/
@[simp]
theorem TauCeti.QuadraticMap.orthogonalGroupBaseChange_reflectionOrthogonal
    (Q : QuadraticForm R M) (v : M) [Invertible (Q v)] :
    orthogonalGroupBaseChange (A := A) Q (reflectionOrthogonal Q v) =
      reflectionOrthogonal (Q.baseChange A) (1 ⊗ₜ v) :=
  Subtype.ext <| by
    rw [coe_orthogonalGroupBaseChange, coe_reflectionOrthogonal, coe_reflectionOrthogonal,
      reflection_baseChange]

/-- **Reflection factorizations extend scalars.** If `g = τ_{v₀} ⋯ τ_{vₙ₋₁}` is a product of
reflections of `Q`, then its scalar extension is the product of the reflections of
`Q.baseChange A` in the vectors `1 ⊗ₜ vᵢ`, in the same order. Applied to the completions of a
number field, a global reflection factorization localizes to one at every place. -/
theorem TauCeti.QuadraticMap.orthogonalGroupBaseChange_prod_ofFn_reflectionOrthogonal
    (Q : QuadraticForm R M) {n : ℕ} (v : Fin n → M) [∀ i, Invertible (Q (v i))] :
    orthogonalGroupBaseChange (A := A) Q (List.ofFn fun i ↦ reflectionOrthogonal Q (v i)).prod =
      (List.ofFn fun i ↦ reflectionOrthogonal (Q.baseChange A) (1 ⊗ₜ v i)).prod := by
  simp only [map_list_prod, List.map_ofFn, Function.comp_def,
    orthogonalGroupBaseChange_reflectionOrthogonal]

end OrthogonalGroup

end CommRing

section ScalarTower

variable {R : Type uR} {A : Type uA} {B : Type uN}
variable [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
variable [Invertible (2 : R)]
variable {M : Type uM} [AddCommGroup M] [Module R M]

namespace QuadraticForm

/-- Direct base change through a scalar tower is isometric to successive base change.

The underlying linear equivalence is the inverse of Mathlib's canonical cancellation
`B ⊗[A] (A ⊗[R] M) ≃ B ⊗[R] M`. -/
def baseChangeBaseChange (Q : QuadraticForm R M) :
    letI : Invertible (2 : A) :=
      (Invertible.map (algebraMap R A) 2).copy 2 (map_ofNat _ _).symm
    (Q.baseChange B).IsometryEquiv ((Q.baseChange A).baseChange B) :=
  letI : Invertible (2 : A) :=
    (Invertible.map (algebraMap R A) 2).copy 2 (map_ofNat _ _).symm
  { toLinearEquiv :=
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M).symm
    map_app' x := by
      have h : ((Q.baseChange A).baseChange B).comp
          (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M).symm.toLinearMap =
          Q.baseChange B := by
        apply baseChange_ext
        intro m
        simp only [QuadraticMap.comp_apply, LinearEquiv.coe_coe,
          TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
          baseChange_tmul, mul_one, smul_assoc, one_smul]
      exact DFunLike.congr_fun h x }

/-- The linear equivalence underlying repeated base change is Mathlib's canonical tensor-product
cancellation, read in the direction from direct to successive base change. -/
@[simp]
theorem baseChangeBaseChange_toLinearEquiv (Q : QuadraticForm R M) :
    (baseChangeBaseChange (A := A) (B := B) Q).toLinearEquiv =
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M).symm :=
  (rfl)

/-- On a pure tensor, the scalar-tower base-change equivalence inserts the intermediate unit
tensor. -/
@[simp]
theorem baseChangeBaseChange_tmul (Q : QuadraticForm R M) (b : B) (m : M) :
    baseChangeBaseChange (A := A) Q (b ⊗ₜ m) = b ⊗ₜ (1 ⊗ₜ m) :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul R A B b m

/-- The inverse scalar-tower base-change equivalence multiplies the intermediate scalar into
the outer tensor factor. -/
@[simp]
theorem baseChangeBaseChange_symm_tmul (Q : QuadraticForm R M)
    (b : B) (a : A) (m : M) :
    (baseChangeBaseChange (A := A) Q).symm (b ⊗ₜ (a ⊗ₜ m)) = (a • b) ⊗ₜ m :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul R A B b m a

end QuadraticForm

section OrthogonalGroup

open TauCeti.QuadraticMap

/-- Conjugating a directly extended orthogonal automorphism by the canonical scalar-tower
equivalence agrees with extending it successively. -/
@[simp]
theorem TauCeti.QuadraticMap.orthogonalGroupBaseChange_baseChange (Q : QuadraticForm R M)
    (g : orthogonalGroup Q) :
    letI : Invertible (2 : A) :=
      (Invertible.map (algebraMap R A) 2).copy 2 (map_ofNat _ _).symm
    (QuadraticForm.baseChangeBaseChange (A := A) (B := B) Q).orthogonalGroupCongr
        (orthogonalGroupBaseChange (A := B) Q g) =
      orthogonalGroupBaseChange (A := B) (Q.baseChange A)
        (orthogonalGroupBaseChange (A := A) Q g) := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  simp only [QuadraticMap.IsometryEquiv.coe_orthogonalGroupCongr_apply,
    coe_orthogonalGroupBaseChange]
  have hfwd : ⇑(QuadraticForm.baseChangeBaseChange (A := A) (B := B) Q) =
      ⇑(TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M).symm := by
    rw [← QuadraticMap.IsometryEquiv.coe_toLinearEquiv,
      QuadraticForm.baseChangeBaseChange_toLinearEquiv]
  have hbwd : ⇑(QuadraticForm.baseChangeBaseChange (A := A) (B := B) Q).symm =
      ⇑(TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M) := by
    rw [← QuadraticMap.IsometryEquiv.coe_toLinearEquiv,
      ← QuadraticMap.IsometryEquiv.coe_symm_toLinearEquiv,
      QuadraticForm.baseChangeBaseChange_toLinearEquiv, LinearEquiv.symm_symm]
  rw [hfwd, hbwd]
  have h := LinearMap.baseChange_baseChange (R := R) (A := A) (B := B)
    ((g : M ≃ₗ[R] M).toLinearMap)
  have hx := congrArg (fun f => f x) h
  convert hx.symm using 1
  · have hB (y : B ⊗[R] M) :
        LinearEquiv.baseChange R B M M (g : M ≃ₗ[R] M) y =
          (g : M ≃ₗ[R] M).toLinearMap.baseChange B y :=
      DFunLike.congr_fun (LinearEquiv.coe_baseChange R B M M (g : M ≃ₗ[R] M)) y
    rw [hB]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  · exact congrArg (fun f => f x)
      (LinearEquiv.coe_baseChange A B (A ⊗[R] M) (A ⊗[R] M)
        (LinearEquiv.baseChange R A M M (g : M ≃ₗ[R] M)))

/-- The special-orthogonal scalar-extension maps satisfy the same scalar-tower law, read through
the canonical inclusion into the orthogonal group. -/
@[simp]
theorem TauCeti.QuadraticMap.specialOrthogonalGroupBaseChange_baseChange [Module.Free R M]
    [Module.Finite R M] (Q : QuadraticForm R M) (g : specialOrthogonalGroup Q) :
    letI : Invertible (2 : A) :=
      (Invertible.map (algebraMap R A) 2).copy 2 (map_ofNat _ _).symm
    (QuadraticForm.baseChangeBaseChange (A := A) (B := B) Q).orthogonalGroupCongr
        (Subgroup.inclusion (specialOrthogonalGroup_le_orthogonalGroup (Q.baseChange B))
          (specialOrthogonalGroupBaseChange (A := B) Q g)) =
      Subgroup.inclusion
        (specialOrthogonalGroup_le_orthogonalGroup ((Q.baseChange A).baseChange B))
        (specialOrthogonalGroupBaseChange (A := B) (Q.baseChange A)
          (specialOrthogonalGroupBaseChange (A := A) Q g)) := by
  simpa only [specialOrthogonalGroupBaseChange_to_orthogonalGroup] using
    orthogonalGroupBaseChange_baseChange Q
      (Subgroup.inclusion (specialOrthogonalGroup_le_orthogonalGroup Q) g)

end OrthogonalGroup

end ScalarTower

section Field

variable {K : Type uR} {L : Type uA} [Field K] [Field L] [Algebra K L]
variable {V : Type uM} [AddCommGroup V] [Module K V]

namespace QuadraticForm

/-- Nondegeneracy of a finite-dimensional quadratic form descends from a field extension. -/
theorem Nondegenerate.of_baseChange [Invertible (2 : K)]
    [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : (Q.baseChange L).Nondegenerate) : Q.Nondegenerate := by
  let : Invertible (2 : L) :=
    (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
  apply QuadraticMap.nondegenerate_associated_iff.mp
  have h := QuadraticMap.nondegenerate_associated_iff.mpr hQ
  rw [associated_baseChange] at h
  exact LinearMap.BilinForm.nondegenerate_of_nondegenerate_baseChange L
    (QuadraticMap.associated Q) (Module.Free.chooseBasis K V) h

/-- On a space of dimension at most one, a quadratic form is anisotropic exactly when its
extension to a nontrivial ring without zero divisors is anisotropic.  Dimension one is sharp:
`⟨1, 1⟩` over `ℚ` is anisotropic, while its extension to `ℂ` is not. -/
@[simp]
theorem anisotropic_baseChange_iff_of_finrank_le_one [Invertible (2 : K)]
    {A : Type*} [CommRing A] [Nontrivial A] [NoZeroDivisors A] [Algebra K A]
    [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hV : Module.finrank K V ≤ 1) :
    (Q.baseChange A).Anisotropic ↔ Q.Anisotropic := by
  refine ⟨fun hQA ↦ ?_, fun hQ x hx ↦ ?_⟩
  · by_contra hQ
    exact not_anisotropic_baseChange hQ hQA
  let b := Module.finBasis K V
  have : Subsingleton (Fin (Module.finrank K V)) := Fin.subsingleton_iff_le_one.mpr hV
  refine (b.baseChange A).ext_elem fun i ↦ ?_
  rw [b.eq_baseChange_repr_tmul_of_subsingleton x i, baseChange_tmul, Algebra.smul_def,
    mul_eq_zero, mul_self_eq_zero] at hx
  rw [map_zero, Finsupp.zero_apply]
  refine hx.resolve_left fun h ↦ b.ne_zero i (hQ _ ?_)
  exact (FaithfulSMul.algebraMap_injective K A).eq_iff.mp (h.trans (map_zero _).symm)

end QuadraticForm

end Field

section Stabilizer

open TauCeti.QuadraticMap

/-- Scalar extension commutes with the stabilizer embedding `Isometry.stabilizerHom` of an
isometric embedding `f : Q_W →qᵢ Q_V`. -/
theorem QuadraticMap.Isometry.specialOrthogonalGroupBaseChange_stabilizerHom
    {K W V : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q_W : QuadraticForm K W} {Q_V : QuadraticForm K V}
    (f : Q_W →qᵢ Q_V) (hW : Q_W.Nondegenerate)
    (L : Type*) [Field L] [Algebra K L]
    (g : specialOrthogonalGroup Q_W) :
    letI : Invertible (2 : L) :=
      (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
    specialOrthogonalGroupBaseChange (A := L) Q_V (f.stabilizerHom hW g) =
      (f.baseChange L).stabilizerHom (QuadraticForm.Nondegenerate.baseChange hW)
        (specialOrthogonalGroupBaseChange (A := L) Q_W g) := by
  let : Invertible (2 : L) :=
    (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro a v
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul]
  congr 1
  refine DFunLike.congr_fun (f.linearMap_ext_of_eqOn_range_of_eqOn_orthogonal hW
    (φ := ((specialOrthogonalGroupBaseChange (A := L) Q_V
        (f.stabilizerHom hW g) : (L ⊗[K] V) ≃ₗ[L] (L ⊗[K] V)).toLinearMap.restrictScalars K).comp
      (TensorProduct.mk K L V 1))
    (ψ := (((f.baseChange L).stabilizerHom (QuadraticForm.Nondegenerate.baseChange hW)
        (specialOrthogonalGroupBaseChange (A := L) Q_W g) :
          (L ⊗[K] V) ≃ₗ[L] (L ⊗[K] V)).toLinearMap.restrictScalars K).comp
      (TensorProduct.mk K L V 1))
    ?_ ?_) v
  · intro w
    simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
      Function.comp_apply, TensorProduct.mk_apply, specialOrthogonalGroupBaseChange_apply_tmul,
      f.stabilizerHom_apply_apply]
    rw [← f.baseChange_tmul 1 w,
      (f.baseChange L).stabilizerHom_apply_apply (QuadraticForm.Nondegenerate.baseChange hW),
      specialOrthogonalGroupBaseChange_apply_tmul, QuadraticMap.Isometry.baseChange_tmul]
  · intro u hu
    have huL : (1 : L) ⊗ₜ[K] u ∈
        LinearMap.BilinForm.orthogonal (Q_V.baseChange L).polarBilin
          (LinearMap.range (f.baseChange L).toLinearMap) := by
      rw [← f.baseChange_orthogonal_range L]
      exact Submodule.tmul_mem_baseChange_of_mem 1 hu
    simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
      Function.comp_apply, TensorProduct.mk_apply, specialOrthogonalGroupBaseChange_apply_tmul,
      f.stabilizerHom_apply_of_mem_orthogonal hW g hu]
    exact ((f.baseChange L).stabilizerHom_apply_of_mem_orthogonal
      (QuadraticForm.Nondegenerate.baseChange hW) _ huL).symm

end Stabilizer

section PolarKernel

open QuadraticMap TauCeti.QuadraticMap

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Invertible (2 : R)]

/-- Pure tensors carry the orthogonal kernel of `u` into that of `1 ⊗ u`. -/
def TauCeti.QuadraticMap.polarKernelBaseChange (Q : QuadraticForm R M) (u : M) :
    LinearMap.ker (Q.polarBilin u) →ₛₗ[algebraMap R A]
      LinearMap.ker ((Q.baseChange A).polarBilin (1 ⊗ₜ[R] u)) where
  toFun w := ⟨1 ⊗ₜ[R] (w : M), by
    rw [LinearMap.mem_ker, polarBilin_apply_apply, QuadraticForm.polar_baseChange_tmul]
    have hw : polar Q u w = 0 := LinearMap.mem_ker.mp w.property
    simp [hw]⟩
  map_add' w w' := by ext; simp [TensorProduct.tmul_add]
  map_smul' r w := by ext; simp [TensorProduct.tmul_smul]

/-- The scalar-extension map on an orthogonal kernel is the pure-tensor map on vectors. -/
@[simp]
theorem TauCeti.QuadraticMap.coe_polarKernelBaseChange_apply (Q : QuadraticForm R M) (u : M)
    (w : LinearMap.ker (Q.polarBilin u)) :
    (polarKernelBaseChange (A := A) Q u w : A ⊗[R] M) = 1 ⊗ₜ[R] (w : M) := (rfl)

end PolarKernel
