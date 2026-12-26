/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.AlgCat.Basic
public import TauCeti.Algebra.TensorProduct.ScalarConj
public import TauCeti.FieldTheory.Galois.AlgebraDescent
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
import TauCeti.Algebra.TensorProduct.Galois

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
the topology of pointwise convergence, for the discrete topology on `L ⊗[k] A`. This topology is
discrete if `A` is an algebra of finite type.

## Main definitions

* `AlgEquiv.scalarExtensionTopology`: the topology of pointwise convergence on the automorphisms of
  a scalar extension, a scoped instance.
* `AlgEquiv.formCocycle`: the cocycle of an isomorphism between two scalar extensions.
* `TauCeti.NonabelianH1.Cocycle.twistedAction`: the action of the Galois group twisted by a cocycle.
* `TauCeti.AlgebraForm`: the isomorphism classes of forms of `A` split by `L`.
* `TauCeti.AlgebraForm.equivNonabelianH1`: the classification of the forms.

## Main results

* `AlgEquiv.discreteTopology_of_finiteType`: this topology is discrete for an algebra of finite
  type.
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

/-- The orbit maps of the scalar-factor action of the Galois group are locally constant. -/
private theorem isLocallyConstant_smul {k L A : Type*} [Field k] [Field L] [Algebra k L]
    [Algebra.IsIntegral k L] [Semiring A] [Algebra k A] (x : L ⊗[k] A) :
    IsLocallyConstant fun σ : Gal(L/k) ↦ σ • x := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ₀ ↦ ?_
  have h : (σ₀ * ·) '' (MulAction.stabilizer Gal(L/k) x : Set Gal(L/k)) ∈ nhds σ₀ :=
    ((Homeomorph.mulLeft σ₀).isOpenMap _ (ScalarAut.stabilizer_isOpen_of_isIntegral x)).mem_nhds
      ⟨1, one_mem _, mul_one σ₀⟩
  filter_upwards [h]
  rintro _ ⟨τ, hτ, rfl⟩
  exact (mul_smul σ₀ τ x).trans (congrArg (σ₀ • ·) hτ)

namespace AlgEquiv

section Topology

variable {k K A X : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K] [Semiring A]
  [Algebra k A] [TopologicalSpace X]

/-- The topology of pointwise convergence on the automorphism group of a scalar extension
`K ⊗[k] A`, for the discrete topology on `K ⊗[k] A`. -/
scoped instance scalarExtensionTopology : TopologicalSpace (K ⊗[k] A ≃ₐ[K] K ⊗[k] A) :=
  ⨅ x : K ⊗[k] A, .induced (fun e ↦ e x) ⊥

/-- A map to the automorphism group of a scalar extension is continuous if and only if its
evaluation at each element is locally constant. -/
theorem continuous_iff_isLocallyConstant {c : X → K ⊗[k] A ≃ₐ[K] K ⊗[k] A} :
    Continuous c ↔ ∀ x, IsLocallyConstant fun t ↦ c t x := by
  simp only [continuous_iInf_rng, continuous_induced_rng]
  exact forall_congr' fun x ↦
    (@IsLocallyConstant.iff_continuous _ _ _ ⊥ (@DiscreteTopology.mk _ ⊥ rfl) _).symm

/-- The automorphism group of the scalar extension of an algebra of finite type is discrete. -/
instance discreteTopology_of_finiteType [Algebra.FiniteType k A] :
    DiscreteTopology (K ⊗[k] A ≃ₐ[K] K ⊗[k] A) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  refine discreteTopology_iff_isOpen_singleton.2 fun e ↦ ?_
  have h : ({e} : Set (K ⊗[k] A ≃ₐ[K] K ⊗[k] A)) =
      ⋂ a ∈ s, {f | f (1 ⊗ₜ[k] a) = e (1 ⊗ₜ[k] a)} := by
    ext f
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ AlgEquiv.coe_toAlgHom_injective ?_⟩
    refine (AlgHom.liftEquiv k K A (K ⊗[k] A)).symm.injective (AlgHom.ext_of_adjoin_eq_top hs ?_)
    intro a ha
    simpa using h a ha
  rw [h]
  exact isOpen_biInter_finset fun a _ ↦
    (continuous_iff_isLocallyConstant.1 continuous_id (1 ⊗ₜ[k] a)).isOpen_fiber _

end Topology

variable {k L A B C : Type*} [Field k] [Field L] [Algebra k L] [Semiring A] [Algebra k A]
  [Semiring B] [Algebra k B] [Semiring C] [Algebra k C]

section Cocycle

variable [Algebra.IsIntegral k L]

/-- **The cocycle of a form.** An isomorphism `φ : L ⊗[k] A ≃ₐ[L] L ⊗[k] B` gives the cocycle
`σ ↦ φ⁻¹ ∘ σ ∘ φ ∘ σ⁻¹` with values in the automorphisms of `L ⊗[k] A`. -/
noncomputable def formCocycle (φ : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) :
    NonabelianH1.Cocycle Gal(L/k) (L ⊗[k] A ≃ₐ[L] L ⊗[k] A) where
  toFun σ := (φ.scalarConj σ).trans φ.symm
  continuous_toFun := continuous_iff_isLocallyConstant.2 fun x ↦ by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ₀ ↦ ?_
    filter_upwards [((isLocallyConstant_smul x).comp_continuous continuous_inv).eventually_eq σ₀,
      (isLocallyConstant_smul (φ (σ₀⁻¹ • x))).eventually_eq σ₀] with σ h h'
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, scalarConj_apply, scalarConj_apply]
    exact congrArg φ.symm ((congrArg (σ • φ ·) h).trans h')
  map_mul' σ τ := AlgEquiv.ext fun x ↦ by
    simp [ScalarAut.mul_smul_tensor, ScalarAut.inv_smul_smul_tensor]

/-- The value of the cocycle of `φ` at `σ` sends `x` to `φ⁻¹ (σ • φ (σ⁻¹ • x))`. -/
@[simp]
theorem formCocycle_apply (φ : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) (σ : Gal(L/k)) (x : L ⊗[k] A) :
    φ.formCocycle σ x = φ.symm (σ • φ (σ⁻¹ • x)) :=
  congrArg φ.symm (φ.scalarConj_apply σ x)

/-- The identity gives the trivial cocycle. -/
@[simp]
theorem formCocycle_refl : (.refl : L ⊗[k] A ≃ₐ[L] L ⊗[k] A).formCocycle = 1 :=
  NonabelianH1.Cocycle.ext fun σ ↦ AlgEquiv.ext fun x ↦ by
    simp [ScalarAut.smul_inv_smul_tensor]

end Cocycle

variable [IsGalois k L]

/-- **Two forms are isomorphic if and only if their cocycles are cohomologous.** -/
theorem mk_formCocycle_eq_iff (φ : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) (ψ : L ⊗[k] A ≃ₐ[L] L ⊗[k] C) :
    NonabelianH1.mk φ.formCocycle = .mk ψ.formCocycle ↔ Nonempty (B ≃ₐ[k] C) := by
  rw [NonabelianH1.mk_eq_mk_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨galoisDescend (φ.symm.trans (a.symm.trans ψ)) fun σ y ↦ ?_⟩
    have h := DFunLike.congr_fun (ha σ) (σ • a.symm (φ.symm y))
    simp only [formCocycle_apply, AlgEquiv.mul_apply, scalarConj_smul_apply,
      ScalarAut.inv_smul_smul_tensor, AlgEquiv.apply_symm_apply] at h
    exact ((AlgEquiv.symm_apply_eq _).1 h).symm
  · rintro ⟨f⟩
    let F : L ⊗[k] B ≃ₐ[L] L ⊗[k] C := Algebra.TensorProduct.congr .refl f
    have hF (σ : Gal(L/k)) (y : L ⊗[k] B) : F (σ • y) = σ • F y :=
      ScalarAut.baseChangeMap_smul (f : B →ₐ[k] C) σ y
    refine ⟨ψ.trans (F.symm.trans φ.symm), fun σ ↦ AlgEquiv.ext fun x ↦ ?_⟩
    have hF' (y : L ⊗[k] C) : F.symm (σ • y) = σ • F.symm y := by
      rw [AlgEquiv.symm_apply_eq, hF, AlgEquiv.apply_symm_apply]
    simp [← hF', ScalarAut.inv_smul_smul_tensor]

/-- A form of `A` is isomorphic to `A` if and only if its cocycle is cohomologous to the trivial
cocycle. -/
theorem mk_formCocycle_eq_one_iff (φ : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) :
    NonabelianH1.mk φ.formCocycle = 1 ↔ Nonempty (A ≃ₐ[k] B) := by
  rw [eq_comm, ← mk_formCocycle_eq_iff .refl φ, formCocycle_refl, NonabelianH1.mk_one]

end AlgEquiv

namespace TauCeti

namespace NonabelianH1.Cocycle

variable {k : Type u} {L : Type v} {A : Type w} [Field k] [Field L] [Algebra k L]

/-- **The twisted action.** A cocycle `c` with values in the automorphisms of `L ⊗[k] A` twists the
action of the Galois group on `L ⊗[k] A` into `x ↦ c σ (σ • x)`. -/
noncomputable def twistedAction [Algebra.IsIntegral k L] [Semiring A] [Algebra k A]
    (c : Cocycle Gal(L/k) (L ⊗[k] A ≃ₐ[L] L ⊗[k] A)) :
    ContinuousSemilinearAction k L (L ⊗[k] A) where
  ρ := .mk' (fun σ ↦ (c σ).toRingEquiv * MulSemiringAction.toRingAut Gal(L/k) (L ⊗[k] A) σ)
    fun σ τ ↦ RingEquiv.ext fun x ↦ by
      have h : c (σ * τ) ((σ * τ) • x) = c σ (σ • c τ (τ • x)) := by
        simp [c.apply_mul, ScalarAut.mul_smul_tensor, ScalarAut.inv_smul_smul_tensor]
      exact h
  semilinear σ l x :=
    (congrArg (c σ) (ScalarAut.smul_smulₛₗ σ l x)).trans (_root_.map_smul (c σ) (σ l) (σ • x))
  open_stabilizer x := by
    have h : IsLocallyConstant fun σ : Gal(L/k) ↦ c σ (σ • x) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun σ₀ ↦ by
        filter_upwards [(isLocallyConstant_smul x).eventually_eq σ₀,
          (AlgEquiv.continuous_iff_isLocallyConstant.1 c.continuous (σ₀ • x)).eventually_eq σ₀]
          with σ h h'
        rw [h, h']
    exact h.isOpen_fiber x

/-- The twisted action of `σ` sends `x` to `c σ (σ • x)`. -/
@[simp]
theorem twistedAction_ρ_apply [Algebra.IsIntegral k L] [Semiring A] [Algebra k A]
    (c : Cocycle Gal(L/k) (L ⊗[k] A ≃ₐ[L] L ⊗[k] A)) (σ : Gal(L/k)) (x : L ⊗[k] A) :
    c.twistedAction.ρ σ x = c σ (σ • x) :=
  (rfl)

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
    Setoid {B : AlgCat.{max v w} k // Nonempty (L ⊗[k] A ≃ₐ[L] L ⊗[k] B)} where
  r B C := Nonempty (B.val ≃ₐ[k] C.val)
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
  Quotient.mk _ ⟨.of k B, ⟨φ⟩⟩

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
  Quotient.inductionOn b fun ⟨B, ⟨φ⟩⟩ ↦ mk B φ

variable [IsGalois k L]

/-- The cohomology class of a form of `A`: the class of the cocycle of any isomorphism
`L ⊗[k] A ≃ₐ[L] L ⊗[k] B`. -/
noncomputable def cohomologyClass :
    AlgebraForm k L A → NonabelianH1 Gal(L/k) (L ⊗[k] A ≃ₐ[L] L ⊗[k] A) :=
  Quotient.lift (fun B ↦ .mk B.property.some.formCocycle) fun _ _ h ↦
    (AlgEquiv.mk_formCocycle_eq_iff _ _).2 h

/-- The cohomology class of a form is the class of its cocycle. -/
@[simp]
theorem cohomologyClass_mk (φ : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) :
    cohomologyClass (mk φ) = .mk φ.formCocycle :=
  (AlgEquiv.mk_formCocycle_eq_iff _ _).2 ⟨.refl⟩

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
