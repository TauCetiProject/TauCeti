/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.AlgCat.Basic
public import TauCeti.Algebra.TensorProduct.ScalarConj.Topology
public import TauCeti.FieldTheory.Galois.Algebra.Descent
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic

/-!
# Forms of an algebra and nonabelian Galois cohomology

Let `L / k` be a Galois extension, possibly of infinite degree, and let `A` be a `k`-algebra. A
*form of `A` split by `L`* is a `k`-algebra `B` with `L ⊗[k] B ≃ₐ[L] L ⊗[k] A`. The forms up to
isomorphism over `k` are in bijection with the nonabelian cohomology
`H¹(Gal(L/k), Aut_L(L ⊗[k] A))`, for the action of the Galois group by conjugation. An isomorphism
`φ : L ⊗[k] A ≃ₐ[L] L ⊗[k] B` gives the cocycle `σ ↦ φ⁻¹ ∘ σ ∘ φ ∘ σ⁻¹`. Conversely, a cocycle `c`
twists the action of the Galois group on `L ⊗[k] A` into `x ↦ c σ (σ • x)`, and the form is the
algebra of its invariants.

The algebra `A` need not be commutative, and no finiteness is assumed. The automorphism group has
the topology of pointwise convergence `AlgEquiv.scalarExtensionTopology`.

## Main definitions

* `AlgEquiv.formCocycle`: the cocycle of an isomorphism between two scalar extensions.
* `TauCeti.NonabelianH1.Cocycle.twistedAction`: the action of the Galois group twisted by a cocycle.
* `TauCeti.AlgebraForm`: the isomorphism classes of forms of `A` split by `L`.
* `TauCeti.AlgebraForm.equivNonabelianH1`: the classification of the forms.

## Main results

* `AlgEquiv.mk_formCocycle_eq_iff`: two forms are isomorphic if and only if their cocycles are
  cohomologous.
* `TauCeti.NonabelianH1.Cocycle.formCocycle_baseChangeEquiv_symm`: every cocycle is the cocycle
  of a form.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, III.1.
* J.-P. Serre, *Local Fields*, Springer, 1979, X.2.
-/

public section

open TauCeti
open scoped TensorProduct AlgEquiv

universe u v w

namespace AlgEquiv

variable {k L A B C : Type*} [Field k] [Field L] [Algebra k L] [Semiring A] [Algebra k A]
  [Semiring B] [Algebra k B] [Semiring C] [Algebra k C]

section Cocycle

variable [Algebra.IsIntegral k L]

/-- **The cocycle of a form.** An isomorphism `φ : L ⊗[k] A ≃ₐ[L] L ⊗[k] B` gives the cocycle
`σ ↦ φ⁻¹ ∘ σ ∘ φ ∘ σ⁻¹` with values in the automorphisms of `L ⊗[k] A`. -/
noncomputable def formCocycle (φ : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) :
    NonabelianH1.Cocycle Gal(L/k) (L ⊗[k] A ≃ₐ[L] L ⊗[k] A) where
  toFun σ := (φ.scalarConj σ).trans φ.symm
  continuous_toFun := continuous_scalarExtension_iff_isLocallyConstant.2 fun x ↦ by
    simp only [AlgEquiv.trans_apply, scalarConj_apply]
    exact (ScalarAut.isLocallyConstant_smul continuous_id'
      ((ScalarAut.isLocallyConstant_smul continuous_inv (.const x)).comp φ)).comp φ.symm
  map_mul' σ τ := AlgEquiv.ext fun x ↦ by simp [ScalarAut.mul_smul_tensor]

/-- The value of the cocycle of `φ` at `σ` sends `x` to `φ⁻¹ (σ • φ (σ⁻¹ • x))`. -/
@[simp]
theorem formCocycle_apply (φ : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) (σ : Gal(L/k)) (x : L ⊗[k] A) :
    φ.formCocycle σ x = φ.symm (σ • φ (σ⁻¹ • x)) :=
  congrArg φ.symm (φ.scalarConj_apply σ x)

/-- The identity gives the trivial cocycle. -/
@[simp]
theorem formCocycle_refl : (.refl : L ⊗[k] A ≃ₐ[L] L ⊗[k] A).formCocycle = 1 :=
  NonabelianH1.Cocycle.ext fun σ ↦ AlgEquiv.ext fun x ↦ by simp

end Cocycle

variable [IsGalois k L]

/-- **Two forms are isomorphic if and only if their cocycles are cohomologous.** -/
theorem mk_formCocycle_eq_iff (φ : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) (ψ : L ⊗[k] A ≃ₐ[L] L ⊗[k] C) :
    NonabelianH1.mk φ.formCocycle = .mk ψ.formCocycle ↔ Nonempty (B ≃ₐ[k] C) := by
  rw [NonabelianH1.mk_eq_mk_iff]
  constructor
  · rintro ⟨a, ha⟩
    -- These group structures serve only to find that `B` and `C` are free, for the descent.
    let := Module.addCommMonoidToAddCommGroup k (M := B)
    let := Module.addCommMonoidToAddCommGroup k (M := C)
    have : Module.Free k B := .of_divisionRing k B
    have : Module.Free k C := .of_divisionRing k C
    refine ⟨galoisDescend (φ.symm.trans (a.symm.trans ψ)) fun σ y ↦ ?_⟩
    have h := DFunLike.congr_fun (ha σ) (σ • a.symm (φ.symm y))
    simp only [formCocycle_apply, AlgEquiv.mul_apply, scalarConj_smul_apply,
      ScalarAut.inv_smul_smul_tensor, AlgEquiv.apply_symm_apply] at h
    exact ((AlgEquiv.symm_apply_eq _).1 h).symm
  · rintro ⟨f⟩
    let F : L ⊗[k] C ≃ₐ[L] L ⊗[k] B := Algebra.TensorProduct.congr .refl f.symm
    have hF (σ : Gal(L/k)) (y : L ⊗[k] C) : F (σ • y) = σ • F y :=
      ScalarAut.baseChangeMap_smul (f.symm : C →ₐ[k] B) σ y
    refine ⟨ψ.trans (F.trans φ.symm), fun σ ↦ AlgEquiv.ext fun x ↦ ?_⟩
    simp [← hF]

/-- A form of `A` is isomorphic to `A` if and only if its cocycle is cohomologous to the trivial
cocycle. -/
theorem mk_formCocycle_eq_one_iff (φ : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) :
    NonabelianH1.mk φ.formCocycle = 1 ↔ Nonempty (A ≃ₐ[k] B) := by
  rw [eq_comm, ← mk_formCocycle_eq_iff .refl φ, formCocycle_refl, NonabelianH1.mk_one]

end AlgEquiv

namespace TauCeti

namespace NonabelianH1.Cocycle

variable {k : Type u} {L : Type v} {A : Type w} [Field k] [Field L] [Algebra k L]

/-- The ring automorphism `x ↦ c σ (σ • x)` of `L ⊗[k] A`, for a cocycle `c`. -/
private noncomputable def twistedRingAut [Semiring A] [Algebra k A]
    (c : Cocycle Gal(L/k) (L ⊗[k] A ≃ₐ[L] L ⊗[k] A)) (σ : Gal(L/k)) : RingAut (L ⊗[k] A) :=
  (c σ).toRingEquiv * (ScalarAut.toAlgAut (A := A) σ).toRingEquiv

/-- The value of `twistedRingAut c σ` at `x` is `c σ (σ • x)`. -/
private theorem twistedRingAut_apply [Semiring A] [Algebra k A]
    (c : Cocycle Gal(L/k) (L ⊗[k] A ≃ₐ[L] L ⊗[k] A)) (σ : Gal(L/k)) (x : L ⊗[k] A) :
    twistedRingAut c σ x = c σ (σ • x) := by
  simp only [twistedRingAut, RingAut.mul_apply, AlgEquiv.coe_toRingEquiv,
    ScalarAut.toAlgAut_apply, ScalarAut.tensorProductMap_eq_smul]

/-- **The twisted action.** A cocycle `c` with values in the automorphisms of `L ⊗[k] A` twists the
action of the Galois group on `L ⊗[k] A` into `x ↦ c σ (σ • x)`. -/
noncomputable def twistedAction [Algebra.IsIntegral k L] [Semiring A] [Algebra k A]
    (c : Cocycle Gal(L/k) (L ⊗[k] A ≃ₐ[L] L ⊗[k] A)) :
    ContinuousSemilinearAction k L (L ⊗[k] A) where
  ρ := .mk' (twistedRingAut c) fun σ τ ↦ RingEquiv.ext fun x ↦ by
    simp [twistedRingAut_apply, RingAut.mul_apply, c.apply_mul, ScalarAut.mul_smul_tensor]
  semilinear σ l x := by
    simp only [MonoidHom.mk'_apply, twistedRingAut_apply, ScalarAut.smul_smulₛₗ,
      _root_.map_smul]
  open_stabilizer x := by
    simp only [MonoidHom.mk'_apply, twistedRingAut_apply]
    exact (AlgEquiv.isLocallyConstant_scalarExtension_apply c.continuous
      (ScalarAut.isLocallyConstant_smul continuous_id' (.const x))).isOpen_fiber x

/-- The twisted action of `σ` sends `x` to `c σ (σ • x)`. -/
@[simp]
theorem twistedAction_ρ_apply [Algebra.IsIntegral k L] [Semiring A] [Algebra k A]
    (c : Cocycle Gal(L/k) (L ⊗[k] A ≃ₐ[L] L ⊗[k] A)) (σ : Gal(L/k)) (x : L ⊗[k] A) :
    c.twistedAction.ρ σ x = c σ (σ • x) := by
  simp only [twistedAction, MonoidHom.mk'_apply, twistedRingAut_apply]

/-- **Every cocycle is the cocycle of a form**, the algebra of invariants of the twisted action. -/
theorem formCocycle_baseChangeEquiv_symm [IsGalois k L] [Semiring A] [Algebra k A]
    (c : Cocycle Gal(L/k) (L ⊗[k] A ≃ₐ[L] L ⊗[k] A)) :
    c.twistedAction.baseChangeEquiv.symm.formCocycle = c :=
  Cocycle.ext fun σ ↦ AlgEquiv.ext fun x ↦ by
    rw [AlgEquiv.formCocycle_apply, AlgEquiv.symm_symm,
      ← ContinuousSemilinearAction.ρ_baseChangeEquiv, AlgEquiv.apply_symm_apply,
      twistedAction_ρ_apply, ScalarAut.smul_inv_smul_tensor]

end NonabelianH1.Cocycle

section Classification

variable (k : Type u) (L : Type v) (A : Type w) [Field k] [Field L] [Algebra k L] [Ring A]
  [Algebra k A]

/-- Two forms of `A` are equivalent if they are isomorphic over `k`. -/
private def algebraFormSetoid :
    Setoid (Σ B : AlgCat.{max v w} k, L ⊗[k] A ≃ₐ[L] L ⊗[k] B) where
  r B C := Nonempty (B.1 ≃ₐ[k] C.1)
  iseqv := ⟨fun _ ↦ ⟨.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.trans f⟩⟩

/-- **The forms of an algebra.** The `k`-algebras `B` with `L ⊗[k] B ≃ₐ[L] L ⊗[k] A`, up to
isomorphism over `k`. -/
def AlgebraForm : Type _ :=
  Quotient (algebraFormSetoid k L A)

namespace AlgebraForm

variable {k L A}

/-- The class of a form `B`, with an isomorphism `φ : L ⊗[k] A ≃ₐ[L] L ⊗[k] B`. The class does not
depend on `φ`, by `TauCeti.AlgebraForm.mk_eq_mk_iff`. -/
def mk {B : Type (max v w)} [Ring B] [Algebra k B] (φ : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) :
    AlgebraForm k L A :=
  Quotient.mk _ ⟨.of k B, φ⟩

variable {B C : Type (max v w)} [Ring B] [Algebra k B] [Ring C] [Algebra k C]

/-- Two forms have the same class if and only if they are isomorphic over `k`. -/
theorem mk_eq_mk_iff (φ : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) (ψ : L ⊗[k] A ≃ₐ[L] L ⊗[k] C) :
    mk φ = mk ψ ↔ Nonempty (B ≃ₐ[k] C) :=
  Quotient.eq

/-- Every element of `TauCeti.AlgebraForm` is the class of a form. -/
@[elab_as_elim]
theorem induction_on {motive : AlgebraForm k L A → Prop} (b : AlgebraForm k L A)
    (mk : ∀ (B : Type (max v w)) [Ring B] [Algebra k B] (φ : L ⊗[k] A ≃ₐ[L] L ⊗[k] B),
      motive (mk φ)) : motive b :=
  Quotient.inductionOn b fun ⟨B, φ⟩ ↦ mk B φ

/-- A function on the forms `φ : L ⊗[k] A ≃ₐ[L] L ⊗[k] B` that is constant on isomorphism classes
over `k` defines a function on `TauCeti.AlgebraForm`. -/
def lift {α : Sort*} (f : ∀ (B : Type (max v w)) [Ring B] [Algebra k B],
      (L ⊗[k] A ≃ₐ[L] L ⊗[k] B) → α)
    (hf : ∀ (B C : Type (max v w)) [Ring B] [Algebra k B] [Ring C] [Algebra k C]
      (φ : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) (ψ : L ⊗[k] A ≃ₐ[L] L ⊗[k] C),
      Nonempty (B ≃ₐ[k] C) → f B φ = f C ψ) :
    AlgebraForm k L A → α :=
  Quotient.lift (fun B ↦ f B.1 B.2) fun B C ↦ hf B.1 C.1 B.2 C.2

/-- The function defined by `f` sends the class of a form `B` with the isomorphism `φ` to
`f B φ`. -/
@[simp]
theorem lift_mk {α : Sort*} (f : ∀ (B : Type (max v w)) [Ring B] [Algebra k B],
      (L ⊗[k] A ≃ₐ[L] L ⊗[k] B) → α)
    (hf : ∀ (B C : Type (max v w)) [Ring B] [Algebra k B] [Ring C] [Algebra k C]
      (φ : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) (ψ : L ⊗[k] A ≃ₐ[L] L ⊗[k] C),
      Nonempty (B ≃ₐ[k] C) → f B φ = f C ψ) (φ : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) :
    lift f hf (mk φ) = f B φ :=
  (rfl)

/-- The base point of the forms of `A` is the class of `A`, in the universe of the forms. -/
instance : One (AlgebraForm k L A) :=
  ⟨mk (Algebra.TensorProduct.congr .refl (ULift.algEquiv : ULift.{v} A ≃ₐ[k] A).symm)⟩

/-- The base point is the class of the scalar extension of `A ≃ₐ[k] ULift A`. -/
theorem one_def : (1 : AlgebraForm k L A) =
    mk (k := k) (L := L) (A := A) (B := ULift.{v} A)
      (Algebra.TensorProduct.congr .refl (ULift.algEquiv : ULift.{v} A ≃ₐ[k] A).symm) :=
  (rfl)

/-- The class of a form is the base point if and only if the form is isomorphic to `A` over `k`. -/
theorem mk_eq_one_iff (φ : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) :
    mk φ = 1 ↔ Nonempty (A ≃ₐ[k] B) := by
  rw [one_def, mk_eq_mk_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨(e.trans ULift.algEquiv).symm⟩, fun ⟨e⟩ ↦ ⟨(ULift.algEquiv.trans e).symm⟩⟩

variable [IsGalois k L]

/-- The cohomology class of a form of `A`: the class of the cocycle of any isomorphism
`L ⊗[k] A ≃ₐ[L] L ⊗[k] B`. -/
noncomputable def cohomologyClass :
    AlgebraForm k L A → NonabelianH1 Gal(L/k) (L ⊗[k] A ≃ₐ[L] L ⊗[k] A) :=
  lift (fun _ _ _ φ ↦ .mk φ.formCocycle) fun _ _ _ _ _ _ φ ψ ↦
    (AlgEquiv.mk_formCocycle_eq_iff φ ψ).2

/-- The cohomology class of a form is the class of its cocycle. -/
@[simp]
theorem cohomologyClass_mk (φ : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) :
    cohomologyClass (mk φ) = .mk φ.formCocycle := by
  rw [cohomologyClass, lift_mk]

/-- The base point has the trivial cohomology class. -/
@[simp]
theorem cohomologyClass_one : cohomologyClass (1 : AlgebraForm k L A) = 1 := by
  rw [one_def, cohomologyClass_mk, AlgEquiv.mk_formCocycle_eq_one_iff]
  exact ⟨ULift.algEquiv.symm⟩

/-- A form is determined by its cohomology class, and every class occurs. -/
theorem cohomologyClass_bijective :
    Function.Bijective (cohomologyClass (k := k) (L := L) (A := A)) := by
  refine ⟨fun b b' h ↦ ?_, fun c ↦ ?_⟩
  · induction b using induction_on with
    | mk B φ =>
      induction b' using induction_on with
      | mk C ψ =>
        rw [cohomologyClass_mk, cohomologyClass_mk, AlgEquiv.mk_formCocycle_eq_iff] at h
        exact (mk_eq_mk_iff φ ψ).2 h
  · induction c using NonabelianH1.induction_on with
    | mk c =>
      exact ⟨mk c.twistedAction.baseChangeEquiv.symm, by
        rw [cohomologyClass_mk, c.formCocycle_baseChangeEquiv_symm]⟩

/-- **The classification of the forms of an algebra.** For a Galois extension `L / k`, the forms of
`A` split by `L` are in bijection with `H¹(Gal(L/k), Aut_L(L ⊗[k] A))`. -/
noncomputable def equivNonabelianH1 :
    AlgebraForm k L A ≃ NonabelianH1 Gal(L/k) (L ⊗[k] A ≃ₐ[L] L ⊗[k] A) :=
  .ofBijective cohomologyClass cohomologyClass_bijective

/-- The classification sends a form to its cohomology class. -/
@[simp]
theorem equivNonabelianH1_apply (b : AlgebraForm k L A) :
    equivNonabelianH1 b = b.cohomologyClass :=
  (rfl)

-- Not `@[simp]`: `equivNonabelianH1_apply` and `cohomologyClass_one` rewrite the left side.
/-- The classification is a map of pointed sets. -/
theorem equivNonabelianH1_one : equivNonabelianH1 (1 : AlgebraForm k L A) = 1 := by
  rw [equivNonabelianH1_apply, cohomologyClass_one]

/-- The inverse of the classification is a map of pointed sets. -/
@[simp]
theorem equivNonabelianH1_symm_one :
    equivNonabelianH1.symm (1 : NonabelianH1 Gal(L/k) (L ⊗[k] A ≃ₐ[L] L ⊗[k] A)) = 1 := by
  rw [Equiv.symm_apply_eq, equivNonabelianH1_one]

/-- The inverse of the classification sends the class of a cocycle `c` to the algebra of invariants
of the action twisted by `c`. -/
@[simp]
theorem equivNonabelianH1_symm_mk (c : NonabelianH1.Cocycle Gal(L/k) (L ⊗[k] A ≃ₐ[L] L ⊗[k] A)) :
    equivNonabelianH1.symm (.mk c) = mk c.twistedAction.baseChangeEquiv.symm := by
  rw [Equiv.symm_apply_eq, equivNonabelianH1_apply, cohomologyClass_mk,
    NonabelianH1.Cocycle.formCocycle_baseChangeEquiv_symm]

end AlgebraForm

end Classification

end TauCeti
