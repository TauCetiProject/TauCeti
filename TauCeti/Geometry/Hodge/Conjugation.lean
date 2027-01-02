/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Module.Equiv.Basic
public import TauCeti.LinearAlgebra.Complex.Conjugation
public import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
public import TauCeti.RingTheory.TensorProduct.IsBaseChange
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Basic.Complex.ConjZPow
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.RingTheory.Flat.IsBaseChange

/-!
# Conjugation and maps on complexifications

This file packages a conjugation on a complex vector space as a conjugate-linear involution and
bundles the canonical conjugation on the tensor complexification of a real vector space. It also
constructs the canonical conjugation on any abstract complexification of an integral module using
Mathlib's `IsBaseChange` interface: it transports coordinatewise conjugation on `ℂ ⊗[ℤ] V` to an
arbitrary complex base-change model and is uniquely characterized by fixing the image of `V`. The
same interface canonically complexifies integral linear maps between abstract complexification
models.

## Main declarations

* `TauCeti.Hodge.Conjugation`: a conjugate-linear involution of a complex vector space.
* `TauCeti.Hodge.complexificationConjugation`: the canonical conjugation on the complexification
  of a real vector space, bundled as a Hodge conjugation.
* `LinearMap.map_eigenspace_baseChange`: canonical conjugation carries each eigenspace of a
  complexified real-linear endomorphism to the eigenspace of the conjugate eigenvalue.
* `Module.Basis.complexificationConjugation_toEquiv_baseChange`: canonical conjugation fixes the
  complexification of a real basis.
* `TauCeti.Hodge.Conjugation.tensorPiEquiv_complexificationConjugation`: in a basis fixed by a
  conjugation, the coordinate identification `ℂ ⊗[ℝ] (ι → ℝ) ≃ W` intertwines the canonical
  conjugation of the complexification with it.
* `TauCeti.Hodge.Conjugation.tensorProduct`: the tensor product of two conjugations.
* `TauCeti.Hodge.Conjugation.tensorProduct_toEquiv_tmul`: its action on pure tensors.
* `TauCeti.Hodge.Conjugation.internalHom`: conjugation on the space of complex-linear maps,
  acting by conjugating the input and output.
* `TauCeti.Hodge.Conjugation.pi`: the product of a family of conjugations, acting coordinatewise.
* `TauCeti.Hodge.Conjugation.conjFiltration`: the conjugate of a complex filtration.
* `TauCeti.Hodge.concreteLatticeConj`: conjugation on the tensor model `ℂ ⊗[ℤ] V`.
* `TauCeti.Hodge.latticeConj`: conjugation on an abstract complex base-change model.
* `TauCeti.Hodge.latticeConj_unique`: uniqueness among conjugate-linear maps fixing the integral
  module.
* `TauCeti.Hodge.Conjugation.restrict`: the conjugation induced on a stable complex subspace.
* `TauCeti.Hodge.Conjugation.quotient`: the conjugation induced on the quotient by a stable
  complex subspace.
* `TauCeti.Hodge.Conjugation.map_comap_eq_comap_map`: a linear map intertwining two conjugations
  exchanges conjugation with taking preimages of subspaces.
* `TauCeti.Hodge.Conjugation.map_prod`: a conjugation acting componentwise on a product carries a
  product subspace to the product of the conjugate subspaces.
* `TauCeti.Hodge.Conjugation.twist`: the twisted real structure `W_ℝ(p)`, the subspace on which a
  conjugation acts by the sign `(-1) ^ p`, equal to `c ^ p • W_ℝ` for every nonzero purely
  imaginary `c` (`TauCeti.Hodge.Conjugation.mem_twist_iff_exists`).
* `TauCeti.Hodge.Conjugation.twistProj`: the projection `x ↦ (x + (-1) ^ p ω x) / 2` onto the real
  twist `W_ℝ(p)` along `W_ℝ(p + 1)`: the real part relative to the signed conjugation
  `(-1) ^ p ω`, whose real points are `W_ℝ(p)` (`TauCeti.Hodge.Conjugation.twist_eq_realPoints`),
  and for `p = 0` the real part (`TauCeti.Hodge.Conjugation.twistProj_zero`); additive maps
  intertwining or anti-intertwining two conjugations carry it to `twistProj p` or
  `twistProj (p + 1)`
  (`TauCeti.Hodge.Conjugation.map_twistProj`,
  `TauCeti.Hodge.Conjugation.map_twistProj_of_conj_eq_neg`). Multiplication by a purely
  imaginary scalar carries `W_ℝ(p)` into `W_ℝ(p + 1)`
  (`TauCeti.Hodge.Conjugation.smul_mem_twist_add_one`), and every vector is
  `π_p x + i π_p (-i x)` (`TauCeti.Hodge.Conjugation.twistProj_add_I_smul_twistProj_neg_I_smul`), so
  `W` is the complexification of each real twist.
* `TauCeti.Hodge.Conjugation.finrank_twist`: the dimension of a real twist over `ℝ` is that of `W`
  over `ℂ`.
* `TauCeti.Hodge.Conjugation.quotientTwistEquiv`: the identification of `W / W_ℝ(p)` with
  `W_ℝ(p - 1)` by `twistProj (p - 1)`, whose kernel is `W_ℝ(p)`
  (`TauCeti.Hodge.Conjugation.ker_twistProj`), so that the two real twists are complementary
  (`TauCeti.Hodge.Conjugation.isCompl_twist_sub_one`) and `twistProj` is the projection onto one
  along the other (`TauCeti.Hodge.Conjugation.twistProj_sub_one_eq_projection`).
* `TauCeti.Hodge.Conjugation.dual`: the twisted transpose of a conjugation, again a conjugation,
  on the complex dual space, with its pointwise description
  `TauCeti.Hodge.Conjugation.dual_toEquiv_apply`.
* `TauCeti.Hodge.Conjugation.map_dualAnnihilator`: a conjugation carries dual annihilators to
  dual annihilators of conjugated subspaces.
* `TauCeti.Hodge.latticeConjugation`: the abstract map bundled as a `Conjugation`.
* `TauCeti.Hodge.integralMapToComplex`: complexification of an integral linear map between abstract
  complexification models.
* `TauCeti.Hodge.tensorLatticeMap` and `TauCeti.Hodge.isBaseChange_tensorLatticeMap`: the tensor
  product of two complexifications is a complexification of the tensor product of the lattices.
* `TauCeti.Hodge.tensorLatticeMap_injective`: a flat tensor product lattice embeds in the tensor
  product of its complexifications.
* `TauCeti.Hodge.latticeConjugation_tensorProduct`: its lattice conjugation is the tensor product
  of the two lattice conjugations.
* `TauCeti.Hodge.dualLatticeMap` and `TauCeti.Hodge.isBaseChange_dualLatticeMap`: the dual of a
  base change of a finite free lattice, such as its rationalification or complexification, is a
  base change of the dual lattice.
* `TauCeti.Hodge.latticeConjugation_dual`: for the complex dual, its lattice conjugation is the
  twisted transpose of the lattice conjugation, and `TauCeti.Hodge.integralMapToComplex_dualMap`
  says that complexifying the transpose of an integral map gives the transpose of its
  complexification.
* `TauCeti.Hodge.homLatticeMap` and `TauCeti.Hodge.isBaseChange_homLatticeMap`: the space of
  complex-linear maps between two complexifications, the source lattice being finite free, is a
  complexification of the space of integral linear maps between the lattices.
* `TauCeti.Hodge.integralMapToComplex_dualTensorHom` and
  `TauCeti.Hodge.integralMapToComplex_dualTensorHomEquiv_symm`: contraction and its inverse
  commute with complexification.
* `TauCeti.Hodge.latticeConjugation_internalHom`: its lattice conjugation is the internal-hom
  conjugation, and `TauCeti.Hodge.integralMapToComplex_lcomp_comp_llcomp` says that complexifying
  pre- and post-composition by integral maps gives pre- and post-composition by their
  complexifications.

The base-change design follows the discussion by Johan Commelin, Andrew Yang, Kevin Buzzard, and
Joël Riou in the `#mathlib4` Zulip thread *Complexifications with a view towards Hodge theory*. The
opposed-filtration formulation that consumes this conjugation is Deligne's, *Théorie de Hodge II*,
§1.2.1.
-/

public section

namespace TauCeti.Hodge

open scoped TensorProduct

universe u v

/-- A conjugation on a complex vector space: a conjugate-linear involution. -/
@[ext]
structure Conjugation (W : Type u) [AddCommGroup W] [Module ℂ W] where
  /-- The conjugate-linear equivalence underlying the conjugation. -/
  toEquiv : W ≃ₛₗ[starRingEnd ℂ] W
  /-- Applying the conjugation twice is the identity. -/
  involutive : Function.Involutive toEquiv

variable (V : Type u) [AddCommGroup V] [Module ℝ V]

/-- The canonical conjugation on the complexification of a real vector space, bundled as a
conjugate-linear involution. -/
noncomputable def complexificationConjugation : Conjugation (ℂ ⊗[ℝ] V) where
  toEquiv := LinearEquiv.ofInvolutive (tmulConj V) (tmulConj_involutive V)
  involutive := tmulConj_involutive V

/-- The bundled canonical conjugation agrees with tensor conjugation on every vector. -/
@[simp]
theorem complexificationConjugation_toEquiv_apply (x : ℂ ⊗[ℝ] V) :
    (complexificationConjugation V).toEquiv x = tmulConj V x := by
  simp [complexificationConjugation]

/-- Canonical conjugation on a complexification conjugates the complex coefficient of a pure
tensor and fixes its real factor. -/
theorem complexificationConjugation_toEquiv_tmul (z : ℂ) (v : V) :
    (complexificationConjugation V).toEquiv (z ⊗ₜ[ℝ] v) =
      (starRingEnd ℂ) z ⊗ₜ[ℝ] v := by
  rw [complexificationConjugation_toEquiv_apply, tmulConj_tmul]

end TauCeti.Hodge

namespace LinearMap

open TauCeti
open scoped TensorProduct

universe u

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- Canonical conjugation carries the `z`-eigenspace of a complexified real-linear endomorphism
to its conjugate-eigenvalue eigenspace. -/
@[simp]
theorem map_eigenspace_baseChange (f : V →ₗ[ℝ] V) (z : ℂ) :
    (Module.End.eigenspace (f.baseChange ℂ) z).map
        (Hodge.complexificationConjugation V).toEquiv.toLinearMap =
      Module.End.eigenspace (f.baseChange ℂ) ((starRingEnd ℂ) z) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    have hx' := Module.End.mem_eigenspace_iff.mp hx
    rw [LinearEquiv.coe_toLinearMap, Hodge.complexificationConjugation_toEquiv_apply]
    calc
      f.baseChange ℂ (tmulConj V x) =
          tmulConj V (f.baseChange ℂ x) := (tmulConj_baseChange f x).symm
      _ = tmulConj V (z • x) := congrArg (tmulConj V) hx'
      _ = (starRingEnd ℂ) z • tmulConj V x := by simp
  · intro x hx
    refine ⟨(Hodge.complexificationConjugation V).toEquiv x, ?_, by simp⟩
    apply Module.End.mem_eigenspace_iff.mpr
    have hx' := Module.End.mem_eigenspace_iff.mp hx
    rw [Hodge.complexificationConjugation_toEquiv_apply]
    calc
      f.baseChange ℂ (tmulConj V x) =
          tmulConj V (f.baseChange ℂ x) := (tmulConj_baseChange f x).symm
      _ = tmulConj V ((starRingEnd ℂ) z • x) := congrArg (tmulConj V) hx'
      _ = z • tmulConj V x := by simp

end LinearMap

namespace Module.Basis

open TauCeti
open scoped TensorProduct

universe u

variable {V : Type u} [AddCommGroup V] [Module ℝ V] {ι : Type*}

/-- The complexification of a real basis is fixed by the conjugation of `ℂ ⊗[ℝ] V`. -/
theorem complexificationConjugation_toEquiv_baseChange (e : Module.Basis ι ℝ V) (i : ι) :
    (Hodge.complexificationConjugation V).toEquiv (e.baseChange ℂ i) = e.baseChange ℂ i := by
  rw [Module.Basis.baseChange_apply, Hodge.complexificationConjugation_toEquiv_tmul, map_one]

end Module.Basis

namespace TauCeti.Hodge

open scoped TensorProduct

namespace Conjugation

variable {W : Type u} [AddCommGroup W] [Module ℂ W]

/-- The inverse of a conjugation is the conjugation itself. -/
@[simp]
theorem toEquiv_symm (ω : Conjugation W) : ω.toEquiv.symm = ω.toEquiv := by
  ext x
  apply ω.toEquiv.injective
  simp [ω.involutive x]

/-- Applying a conjugation twice returns the original vector. -/
@[simp]
theorem apply_apply (ω : Conjugation W) (x : W) : ω.toEquiv (ω.toEquiv x) = x :=
  ω.involutive x

/-- In a basis fixed by a conjugation, the coordinates of a conjugate vector are the conjugate
coordinates. -/
theorem repr_toEquiv_of_fixed (ω : Conjugation W) {ι : Type*} (e : Module.Basis ι ℂ W)
    (he : ∀ i, ω.toEquiv (e i) = e i) (x : W) (i : ι) :
    e.repr (ω.toEquiv x) i = starRingEnd ℂ (e.repr x i) :=
  e.repr_map_of_forall_map_eq ω.toEquiv.toLinearMap he x i

/-- In a basis `e` of `W` fixed by a conjugation `ω`, the identification
`ℂ ⊗[ℝ] (ι → ℝ) ≃ W` intertwines the canonical conjugation of the complexification with `ω`. -/
theorem tensorPiEquiv_complexificationConjugation (ω : Conjugation W) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : Module.Basis ι ℂ W) (he : ∀ i, ω.toEquiv (e i) = e i)
    (x : ℂ ⊗[ℝ] (ι → ℝ)) :
    e.tensorPiEquiv ℝ ((complexificationConjugation (ι → ℝ)).toEquiv x) =
      ω.toEquiv (e.tensorPiEquiv ℝ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z y => simp [LinearEquiv.map_smulₛₗ, map_sum, he, -Complex.coe_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

section TensorProduct

variable {W₁ : Type u} {W₂ : Type v} [AddCommGroup W₁] [Module ℂ W₁]
  [AddCommGroup W₂] [Module ℂ W₂]

/-- The tensor product of two conjugate-linear involutions. -/
def tensorProduct (ω₁ : Conjugation W₁) (ω₂ : Conjugation W₂) :
    Conjugation (W₁ ⊗[ℂ] W₂) where
  toEquiv := TensorProduct.congr ω₁.toEquiv ω₂.toEquiv
  involutive x := by
    simpa only [TensorProduct.congr_symm, toEquiv_symm] using
      (TensorProduct.congr ω₁.toEquiv ω₂.toEquiv).symm_apply_apply x

/-- Tensor-product conjugation acts componentwise on pure tensors. -/
@[simp]
theorem tensorProduct_toEquiv_tmul (ω₁ : Conjugation W₁) (ω₂ : Conjugation W₂)
    (x : W₁) (y : W₂) :
    (ω₁.tensorProduct ω₂).toEquiv (x ⊗ₜ[ℂ] y) = ω₁.toEquiv x ⊗ₜ[ℂ] ω₂.toEquiv y := by
  simp only [tensorProduct, TensorProduct.congr_tmul]

end TensorProduct

section InternalHom

variable {W₁ : Type u} {W₂ : Type v} [AddCommGroup W₁] [Module ℂ W₁]
  [AddCommGroup W₂] [Module ℂ W₂]

/-- The conjugation on the internal hom of two complex vector spaces with conjugation. It sends
`f : W₁ →ₗ[ℂ] W₂` to `x ↦ ω₂ (f (ω₁ x))`. -/
def internalHom (ω₁ : Conjugation W₁) (ω₂ : Conjugation W₂) :
    Conjugation (W₁ →ₗ[ℂ] W₂) where
  toEquiv := ω₁.toEquiv.arrowCongr ω₂.toEquiv
  involutive := fun f ↦ by
    ext x
    simp [ω₁.toEquiv_symm]

/-- Conjugation on an internal hom conjugates the input and output. -/
@[simp]
theorem internalHom_toEquiv_apply_apply (ω₁ : Conjugation W₁) (ω₂ : Conjugation W₂)
    (f : W₁ →ₗ[ℂ] W₂) (x : W₁) :
    (ω₁.internalHom ω₂).toEquiv f x = ω₂.toEquiv (f (ω₁.toEquiv x)) := by
  simp [internalHom, ω₁.toEquiv_symm]

/-- A complex-linear map is fixed by the internal-hom conjugation exactly when it intertwines the
two conjugations. -/
theorem internalHom_toEquiv_eq_self_iff (ω₁ : Conjugation W₁) (ω₂ : Conjugation W₂)
    (f : W₁ →ₗ[ℂ] W₂) :
    (ω₁.internalHom ω₂).toEquiv f = f ↔ ∀ x, f (ω₁.toEquiv x) = ω₂.toEquiv (f x) := by
  refine ⟨fun h x ↦ ?_, fun h ↦ LinearMap.ext fun x ↦ ?_⟩
  · conv_lhs => rw [← h]
    rw [internalHom_toEquiv_apply_apply, apply_apply]
  · rw [internalHom_toEquiv_apply_apply, h, apply_apply]

end InternalHom

section Pi

variable {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]

/-- The product of a family of conjugations, acting coordinatewise on the product of the complex
vector spaces. -/
def pi (ω : ∀ i, Conjugation (W i)) : Conjugation (∀ i, W i) where
  toEquiv := LinearEquiv.piCongrRightₛₗ fun i ↦ (ω i).toEquiv
  involutive x := funext fun i ↦ by simp

/-- The product conjugation acts coordinatewise. -/
@[simp]
theorem pi_toEquiv_apply (ω : ∀ i, Conjugation (W i)) (x : ∀ i, W i) (i : ι) :
    (pi ω).toEquiv x i = (ω i).toEquiv (x i) :=
  LinearEquiv.piCongrRightₛₗ_apply _ x i

end Pi

/-- Mapping a complex subspace twice by a conjugation returns the original subspace. -/
@[simp]
theorem map_map_eq_self (ω : Conjugation W) (U : Submodule ℂ W) :
    (U.map ω.toEquiv.toLinearMap).map ω.toEquiv.toLinearMap = U := by
  have h : (U.map ω.toEquiv.toLinearMap).map ω.toEquiv.symm.toLinearMap = U :=
    (Submodule.map_symm_eq_iff ω.toEquiv).2 rfl
  simpa only [ω.toEquiv_symm] using h

/-- The conjugate filtration obtained by mapping each step through a conjugation. -/
def conjFiltration (ω : Conjugation W) (F : ℤ → Submodule ℂ W) (p : ℤ) :
    Submodule ℂ W :=
  (F p).map ω.toEquiv.toLinearMap

/-- A conjugate filtration step is the image of the original step under conjugation. -/
theorem conjFiltration_def (ω : Conjugation W) (F : ℤ → Submodule ℂ W) (p : ℤ) :
    ω.conjFiltration F p = (F p).map ω.toEquiv.toLinearMap :=
  (rfl)

/-- Conjugating an antitone filtration produces an antitone filtration. -/
theorem conjFiltration_antitone (ω : Conjugation W) {F : ℤ → Submodule ℂ W}
    (hF : Antitone F) : Antitone (ω.conjFiltration F) :=
  fun _ _ hpq ↦ Submodule.map_mono (hF hpq)

/-- Membership in a conjugate filtration step is detected by applying the conjugation. -/
@[simp]
theorem mem_conjFiltration_iff (ω : Conjugation W) (F : ℤ → Submodule ℂ W) (p : ℤ) (x : W) :
    x ∈ ω.conjFiltration F p ↔ ω.toEquiv x ∈ F p := by
  simp [conjFiltration, ω.toEquiv_symm]

/-- Applying conjugation to a conjugate filtration step recovers the original step. -/
@[simp]
theorem map_conjFiltration (ω : Conjugation W) (F : ℤ → Submodule ℂ W) (p : ℤ) :
    (ω.conjFiltration F p).map ω.toEquiv.toLinearMap = F p :=
  ω.map_map_eq_self (F p)

variable {W' : Type v} [AddCommGroup W'] [Module ℂ W']

/-- A linear map commuting with two conjugations carries the conjugate of a preserved filtration
step into the corresponding conjugate filtration step. -/
theorem map_conjFiltration_le (ω : Conjugation W) (ω' : Conjugation W')
    (F : ℤ → Submodule ℂ W) (F' : ℤ → Submodule ℂ W') (f : W →ₗ[ℂ] W')
    (hcomm : ∀ x, f (ω.toEquiv x) = ω'.toEquiv (f x)) {p : ℤ}
    (hF : (F p).map f ≤ F' p) :
    (ω.conjFiltration F p).map f ≤ ω'.conjFiltration F' p := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨f x, hF ⟨x, hx, rfl⟩, (hcomm x).symm⟩

/-- A conjugation restricted to a stable complex subspace is involutive. -/
private theorem restrict_involutive (ω : Conjugation W) {U : Submodule ℂ W}
    (hU : ∀ x ∈ U, ω.toEquiv x ∈ U) :
    Function.Involutive (ω.toEquiv.toLinearMap.restrict hU) := fun x ↦ by
  ext
  simp

/-- The conjugation induced on a complex subspace stable under a given conjugation. -/
def restrict (ω : Conjugation W) {U : Submodule ℂ W}
    (hU : ∀ x ∈ U, ω.toEquiv x ∈ U) : Conjugation U where
  toEquiv := LinearEquiv.ofInvolutive _ (ω.restrict_involutive hU)
  involutive := ω.restrict_involutive hU

/-- A restricted conjugation acts as the ambient one. -/
@[simp]
theorem restrict_toEquiv_apply (ω : Conjugation W) {U : Submodule ℂ W}
    (hU : ∀ x ∈ U, ω.toEquiv x ∈ U) (x : U) :
    ((ω.restrict hU).toEquiv x : W) = ω.toEquiv x :=
  (rfl)

/-- Conjugating inside a stable subspace is conjugating in the ambient space: the image of an
intersection with the subspace under the restricted conjugation is the intersection with the
conjugate subspace. -/
@[simp]
theorem map_restrict_comap_subtype (ω : Conjugation W) {U : Submodule ℂ W}
    (hU : ∀ x ∈ U, ω.toEquiv x ∈ U) (A : Submodule ℂ W) :
    (A.comap U.subtype).map (ω.restrict hU).toEquiv.toLinearMap =
      (A.map ω.toEquiv.toLinearMap).comap U.subtype := by
  ext x
  simp

/-- A linear map intertwining two conjugations exchanges conjugating a preimage with taking the
preimage of the conjugate. -/
theorem map_comap_eq_comap_map {W' : Type v} [AddCommGroup W'] [Module ℂ W']
    (ω : Conjugation W) (ω' : Conjugation W') (f : W →ₗ[ℂ] W')
    (hf : ∀ x, f (ω.toEquiv x) = ω'.toEquiv (f x)) (A : Submodule ℂ W') :
    (A.comap f).map ω.toEquiv.toLinearMap = (A.map ω'.toEquiv.toLinearMap).comap f := by
  ext x
  simp [hf]

/-- The conjugation induced on a quotient by a stable complex subspace is involutive. -/
private theorem quotient_involutive (ω : Conjugation W) {U : Submodule ℂ W}
    (hU : ∀ x ∈ U, ω.toEquiv x ∈ U) :
    Function.Involutive (U.mapQ U ω.toEquiv.toLinearMap fun x hx ↦ hU x hx) := fun x ↦
  Submodule.Quotient.induction_on _ x fun y ↦
    congrArg Submodule.Quotient.mk (ω.apply_apply y)

/-- The conjugation induced on the quotient of a complex vector space by a stable subspace. -/
def quotient (ω : Conjugation W) {U : Submodule ℂ W}
    (hU : ∀ x ∈ U, ω.toEquiv x ∈ U) : Conjugation (W ⧸ U) where
  toEquiv := LinearEquiv.ofInvolutive _ (ω.quotient_involutive hU)
  involutive := ω.quotient_involutive hU

/-- The induced conjugation on a quotient acts on classes through the ambient conjugation. -/
@[simp]
theorem quotient_toEquiv_mk (ω : Conjugation W) {U : Submodule ℂ W}
    (hU : ∀ x ∈ U, ω.toEquiv x ∈ U) (x : W) :
    (ω.quotient hU).toEquiv (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (ω.toEquiv x) :=
  (rfl)

/-- The real twist `ω.twist p` of a conjugation `ω`: the real subspace of vectors on which `ω`
acts as the sign `(-1) ^ p`. For `p = 0` it is the space of real points of `ω`
(`TauCeti.Hodge.Conjugation.twist_zero`); for every nonzero purely imaginary `c`, such as `2πi`,
it is `c ^ p` times the real points (`TauCeti.Hodge.Conjugation.mem_twist_iff_exists`). It is
the twisted real structure `W_ℝ(p) = (2πi)ᵖ W_ℝ`. -/
def twist (ω : Conjugation W) (p : ℤ) : Submodule ℝ W where
  carrier := {x | ω.toEquiv x = p.negOnePow • x}
  add_mem' {x y} (hx : ω.toEquiv x = _) (hy : ω.toEquiv y = _) := by
    rw [Set.mem_ofPred_eq, map_add, hx, hy, smul_add]
  zero_mem' := by simp
  smul_mem' r x (hx : ω.toEquiv x = _) := by
    -- `Complex.coe_smul` turns the real action into the complex one, which the semilinearity of
    -- `ω` speaks about.
    rw [Set.mem_ofPred_eq, ← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, hx,
      smul_comm]

/-- Membership in a real twist: conjugation acts by the sign `(-1) ^ p`. -/
@[simp]
theorem mem_twist (ω : Conjugation W) {p : ℤ} {x : W} :
    x ∈ ω.twist p ↔ ω.toEquiv x = p.negOnePow • x :=
  (Iff.rfl)

/-- The untwisted real twist is the space of real points. -/
theorem twist_zero (ω : Conjugation W) : ω.twist 0 = realPoints ω.toEquiv.toLinearMap := by
  ext x
  simp

/-- An additive map intertwining two conjugations carries each real twist of the first into the
same real twist of the second. -/
theorem map_mem_twist {W' : Type v} [AddCommGroup W'] [Module ℂ W'] {F : Type*}
    [FunLike F W W'] [AddMonoidHomClass F W W'] (ω : Conjugation W) (ω' : Conjugation W') {f : F}
    (hf : ∀ x, ω'.toEquiv (f x) = f (ω.toEquiv x))
    {p : ℤ} {x : W} (hx : x ∈ ω.twist p) : f x ∈ ω'.twist p := by
  rw [mem_twist] at hx ⊢
  rw [hf, hx, Units.smul_def, map_zsmul, ← Units.smul_def]

/-- An injective additive map intertwining two conjugations reflects membership in each real
twist. -/
theorem map_mem_twist_iff {W' : Type v} [AddCommGroup W'] [Module ℂ W'] {F : Type*}
    [FunLike F W W'] [AddMonoidHomClass F W W'] (ω : Conjugation W) (ω' : Conjugation W') {f : F}
    (hf : ∀ x, ω'.toEquiv (f x) = f (ω.toEquiv x)) (hinj : Function.Injective f) {p : ℤ}
    {x : W} : f x ∈ ω'.twist p ↔ x ∈ ω.twist p := by
  rw [mem_twist, mem_twist, hf, ← map_zsmul_unit, hinj.eq_iff]

/-- An additive map anti-intertwining two conjugations raises real twists by one. -/
theorem map_mem_twist_add_one {W' : Type v} [AddCommGroup W'] [Module ℂ W'] {F : Type*}
    [FunLike F W W'] [AddMonoidHomClass F W W'] (ω : Conjugation W) (ω' : Conjugation W') {f : F}
    (hf : ∀ x, ω'.toEquiv (f x) = -f (ω.toEquiv x))
    {p : ℤ} {x : W} (hx : x ∈ ω.twist p) : f x ∈ ω'.twist (p + 1) := by
  rw [mem_twist] at hx ⊢
  rw [hf, hx, Int.negOnePow_succ, Units.smul_def, map_zsmul, Units.smul_def, Units.val_neg,
    neg_smul]

/-- A conjugation commutes with real scalars. -/
theorem toEquiv_real_smul (ω : Conjugation W) (r : ℝ) (x : W) :
    ω.toEquiv (r • x) = r • ω.toEquiv x := by
  rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]

/-- The real twist `ω.twist p` is the space of real points of the signed conjugation
`(-1) ^ p ω`. -/
theorem twist_eq_realPoints (ω : Conjugation W) (p : ℤ) :
    ω.twist p = realPoints (p.negOnePow • ω.toEquiv.toLinearMap) := by
  ext x
  rw [mem_twist, mem_realPoints, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap]
  constructor <;> intro h
  · rw [h, smul_smul, Int.units_mul_self, one_smul]
  · rw [← h, smul_smul, Int.units_mul_self, one_smul, h]

/-- The signed conjugation `(-1) ^ p ω` is involutive. -/
private theorem involutive_negOnePow_smul (ω : Conjugation W) (p : ℤ) :
    Function.Involutive (p.negOnePow • ω.toEquiv.toLinearMap) := fun x ↦ by
  rcases Int.units_eq_one_or p.negOnePow with h | h <;> simp [h]

/-- The dimension of a real twist over `ℝ` is the dimension of `W` over `ℂ`. Both sides are `0` if
`W` is infinite-dimensional. -/
@[simp]
theorem finrank_twist (ω : Conjugation W) (p : ℤ) :
    Module.finrank ℝ (ω.twist p) = Module.finrank ℂ W := by
  rw [twist_eq_realPoints, finrank_realPoints (ω.involutive_negOnePow_smul p)]

/-- The projection `x ↦ (x + (-1) ^ p ω x) / 2` of `W` onto the real twist `ω.twist p`, along
`ω.twist (p + 1)`: the real part `TauCeti.conjRealPart` relative to the signed conjugation
`(-1) ^ p ω`. For `p = 0` it is the real part `x ↦ (x + ω x) / 2`. -/
noncomputable def twistProj (ω : Conjugation W) (p : ℤ) : W →ₗ[ℝ] W where
  toFun := conjRealPart (p.negOnePow • ω.toEquiv.toLinearMap)
  map_add' x y := by
    simp only [conjRealPart_def, map_add, smul_add]
    abel
  map_smul' r x := by
    simp only [conjRealPart_def, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
        RingHom.id_apply,
      toEquiv_real_smul, smul_comm p.negOnePow r, smul_comm (2⁻¹ : ℝ) r, smul_add]

/-- The projection to a real twist is the real part relative to the signed conjugation
`(-1) ^ p ω`. -/
theorem twistProj_eq_conjRealPart (ω : Conjugation W) (p : ℤ) (x : W) :
    ω.twistProj p x = conjRealPart (p.negOnePow • ω.toEquiv.toLinearMap) x :=
  (rfl)

theorem twistProj_apply (ω : Conjugation W) (p : ℤ) (x : W) :
    ω.twistProj p x = (2⁻¹ : ℝ) • (x + p.negOnePow • ω.toEquiv x) :=
  conjRealPart_def x

/-- The projection to the untwisted real twist is the real part `TauCeti.conjRealPart`. -/
theorem twistProj_zero (ω : Conjugation W) (x : W) :
    ω.twistProj 0 x = conjRealPart ω.toEquiv.toLinearMap x := by
  rw [twistProj_eq_conjRealPart, Int.negOnePow_zero, one_smul]

/-- Twice the projection to a real twist is `x + (-1) ^ p ω x`. -/
theorem two_nsmul_twistProj (ω : Conjugation W) (p : ℤ) (x : W) :
    2 • ω.twistProj p x = x + p.negOnePow • ω.toEquiv x := by
  rw [twistProj_apply, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

/-- Conjugation acts on the projection to a real twist by the sign `(-1) ^ p`. -/
theorem conj_twistProj (ω : Conjugation W) (p : ℤ) (x : W) :
    ω.toEquiv (ω.twistProj p x) = p.negOnePow • ω.twistProj p x := by
  rcases Int.units_eq_one_or p.negOnePow with h | h <;>
    simp [twistProj_apply, toEquiv_real_smul, h, add_comm]

/-- The projection to a real twist lands in the real twist. -/
theorem twistProj_mem (ω : Conjugation W) (p : ℤ) (x : W) : ω.twistProj p x ∈ ω.twist p := by
  rw [twistProj_eq_conjRealPart, twist_eq_realPoints]
  exact conjRealPart_mem (ω.involutive_negOnePow_smul p) x

/-- The projection to a real twist fixes the real twist. -/
theorem twistProj_of_mem (ω : Conjugation W) {p : ℤ} {x : W} (hx : x ∈ ω.twist p) :
    ω.twistProj p x = x := by
  rw [twistProj_eq_conjRealPart, conjRealPart_of_mem (ω.twist_eq_realPoints p ▸ hx)]

/-- The projections to the real twists `ω.twist p` and `ω.twist (p - 1)` add up to the
identity. -/
theorem twistProj_add_twistProj_sub_one (ω : Conjugation W) (p : ℤ) (x : W) :
    ω.twistProj p x + ω.twistProj (p - 1) x = x := by
  rcases Int.units_eq_one_or p.negOnePow with h | h <;>
    simp only [twistProj_apply, Int.negOnePow_sub, Int.negOnePow_one, h, Units.smul_def,
      Units.val_mul, Units.val_neg, Units.val_one] <;> module

/-- The projection to the real twist `ω.twist p` kills the real twist `ω.twist (p + 1)`. -/
theorem twistProj_eq_zero_of_mem (ω : Conjugation W) {p : ℤ} {x : W}
    (hx : x ∈ ω.twist (p + 1)) : ω.twistProj p x = 0 := by
  have h := ω.twistProj_add_twistProj_sub_one (p + 1) x
  rwa [add_sub_cancel_right, ω.twistProj_of_mem hx, add_eq_left] at h

/-- The kernel of the projection to the real twist `ω.twist p` is `ω.twist (p + 1)`. -/
@[simp]
theorem ker_twistProj (ω : Conjugation W) (p : ℤ) :
    LinearMap.ker (ω.twistProj p) = ω.twist (p + 1) := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ω.twistProj_eq_zero_of_mem hx
  have h := ω.twistProj_add_twistProj_sub_one (p + 1) x
  rw [add_sub_cancel_right, LinearMap.mem_ker.1 hx, add_zero] at h
  exact h ▸ ω.twistProj_mem (p + 1) x

/-- The map `ω.twistProj p` is a projection onto the real twist `ω.twist p`. -/
theorem isProj_twistProj (ω : Conjugation W) (p : ℤ) :
    LinearMap.IsProj (ω.twist p) (ω.twistProj p) :=
  ⟨ω.twistProj_mem p, fun _ ↦ ω.twistProj_of_mem⟩

/-- The range of the projection to the real twist `ω.twist p` is `ω.twist p`. -/
@[simp]
theorem range_twistProj (ω : Conjugation W) (p : ℤ) :
    LinearMap.range (ω.twistProj p) = ω.twist p :=
  (ω.isProj_twistProj p).range

/-- Two consecutive real twists are complementary: `W = W_ℝ(p) ⊕ W_ℝ(p - 1)`. -/
theorem isCompl_twist_sub_one (ω : Conjugation W) (p : ℤ) :
    IsCompl (ω.twist p) (ω.twist (p - 1)) := by
  simpa using (ω.isProj_twistProj (p - 1)).isCompl.symm

/-- The map `ω.twistProj (p - 1)` is the projection onto `ω.twist (p - 1)` along the complementary
real twist `ω.twist p`. -/
theorem twistProj_sub_one_eq_projection (ω : Conjugation W) (p : ℤ) :
    ω.twistProj (p - 1) =
      (ω.twist (p - 1)).projection (ω.twist p) (ω.isCompl_twist_sub_one p).symm := by
  simpa using LinearMap.IsIdempotentElem.eq_projection (ω.isProj_twistProj (p - 1)).isIdempotentElem

/-- The quotient of `W` by the real twist `ω.twist p` is the real twist `ω.twist (p - 1)`, through
the projection `x ↦ (x + (-1) ^ (p - 1) ω x) / 2`. For `W = ℂ` and `p = 1` this is the
identification `ℂ / iℝ ≃ ℝ` by the real part. -/
noncomputable def quotientTwistEquiv (ω : Conjugation W) (p : ℤ) :
    (W ⧸ ω.twist p) ≃ₗ[ℝ] ω.twist (p - 1) :=
  Submodule.quotientEquivOfIsCompl _ _ (ω.isCompl_twist_sub_one p)

/-- A vector of `ω.twist (p - 1)` corresponds to its own class in `W ⧸ ω.twist p`. -/
@[simp]
theorem quotientTwistEquiv_symm_apply (ω : Conjugation W) (p : ℤ) (x : ω.twist (p - 1)) :
    (ω.quotientTwistEquiv p).symm x = Submodule.Quotient.mk (x : W) :=
  Submodule.quotientEquivOfIsCompl_symm_apply _ _ _ x

/-- The identification of `W ⧸ ω.twist p` with `ω.twist (p - 1)` sends the class of `x` to the
projection of `x`. -/
@[simp]
theorem coe_quotientTwistEquiv_mk (ω : Conjugation W) (p : ℤ) (x : W) :
    (ω.quotientTwistEquiv p (Submodule.Quotient.mk x) : W) = ω.twistProj (p - 1) x := by
  simp [quotientTwistEquiv, twistProj_sub_one_eq_projection]

/-- An additive map intertwining two conjugations commutes with the projections to a real
twist. -/
theorem map_twistProj {W' : Type v} [AddCommGroup W'] [Module ℂ W'] {F : Type*} [FunLike F W W']
    [AddMonoidHomClass F W W'] (ω : Conjugation W) (ω' : Conjugation W') {f : F}
    (hf : ∀ x, ω'.toEquiv (f x) = f (ω.toEquiv x)) (p : ℤ) (x : W) :
    f (ω.twistProj p x) = ω'.twistProj p (f x) := by
  simp only [twistProj_apply, ← Nat.cast_ofNat (R := ℝ) (n := 2), map_inv_natCast_smul f ℝ ℝ,
    map_add, Units.smul_def, map_zsmul, hf]

/-- An additive map anti-intertwining two conjugations carries the projection to the real twist
`ω.twist p` to the projection to `ω'.twist (p + 1)`. -/
theorem map_twistProj_of_conj_eq_neg {W' : Type v} [AddCommGroup W'] [Module ℂ W'] {F : Type*}
    [FunLike F W W'] [AddMonoidHomClass F W W'] (ω : Conjugation W) (ω' : Conjugation W') {f : F}
    (hf : ∀ x, ω'.toEquiv (f x) = -f (ω.toEquiv x)) (p : ℤ) (x : W) :
    f (ω.twistProj p x) = ω'.twistProj (p + 1) (f x) := by
  simp only [twistProj_apply, ← Nat.cast_ofNat (R := ℝ) (n := 2), map_inv_natCast_smul f ℝ ℝ,
    map_add, Units.smul_def, map_zsmul, hf, Int.negOnePow_succ, Units.val_neg, smul_neg, neg_smul,
    neg_neg]

/-- A conjugation anticommutes with multiplication by a purely imaginary scalar. -/
theorem toEquiv_smul_of_conj_eq_neg (ω : Conjugation W) {c : ℂ} (hc : starRingEnd ℂ c = -c)
    (x : W) : ω.toEquiv (c • x) = -(c • ω.toEquiv x) := by
  rw [map_smulₛₗ, hc, neg_smul]

/-- Multiplication by a purely imaginary scalar carries the real twist `ω.twist p` into
`ω.twist (p + 1)`. -/
theorem smul_mem_twist_add_one (ω : Conjugation W) {c : ℂ} (hc : starRingEnd ℂ c = -c) {p : ℤ}
    {x : W} (hx : x ∈ ω.twist p) : c • x ∈ ω.twist (p + 1) :=
  ω.map_mem_twist_add_one ω (f := DistribSMul.toAddMonoidHom W c)
    (ω.toEquiv_smul_of_conj_eq_neg hc) hx

/-- Every vector is `π_p x + i π_p (-i x)`, where `π_p` is the projection to the real twist
`ω.twist p`: the space is the complexification of each of its real twists. -/
theorem twistProj_add_I_smul_twistProj_neg_I_smul (ω : Conjugation W) (p : ℤ) (x : W) :
    ω.twistProj p x + Complex.I • ω.twistProj p (-Complex.I • x) = x := by
  have h := ω.map_twistProj_of_conj_eq_neg ω (f := DistribSMul.toAddMonoidHom W Complex.I)
    (ω.toEquiv_smul_of_conj_eq_neg Complex.conj_I) p (-Complex.I • x)
  simp only [DistribSMul.toAddMonoidHom_apply, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
    one_smul] at h
  rw [h, add_comm]
  simpa using ω.twistProj_add_twistProj_sub_one (p + 1) x

/-- For a nonzero purely imaginary `c`, the real twist `ω.twist p` consists of the vectors
`c ^ p • y` with `y` a real point of `ω`. With `c = 2πi` this is the description
`W_ℝ(p) = (2πi)ᵖ W_ℝ`. -/
theorem mem_twist_iff_exists (ω : Conjugation W) {c : ℂ} (hc : starRingEnd ℂ c = -c)
    (hc0 : c ≠ 0) {p : ℤ} {x : W} :
    x ∈ ω.twist p ↔ ∃ y, ω.toEquiv y = y ∧ x = c ^ p • y := by
  have hu : ((p.negOnePow : ℤ) : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or p.negOnePow with h | h <;> simp [h]
  have hcp : c ^ p ≠ 0 := zpow_ne_zero p hc0
  rw [mem_twist, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
  constructor
  · intro hx
    refine ⟨(c ^ p)⁻¹ • x, ?_, ?_⟩
    · rw [map_smulₛₗ, hx, map_inv₀, Complex.conj_zpow_of_conj_eq_neg hc, smul_smul]
      congr 1
      field_simp
    · rw [smul_smul, mul_inv_cancel₀ hcp, one_smul]
  · rintro ⟨y, hy, rfl⟩
    rw [map_smulₛₗ, hy, Complex.conj_zpow_of_conj_eq_neg hc, smul_smul]

/-- The twisted transpose of a conjugation `ω`: a functional `φ` acts by conjugating the values
of `φ` along `ω`. It is again an involution, so it packages as a conjugation on the dual space;
see `TauCeti.Hodge.Conjugation.dual_toEquiv_apply` for its pointwise description. -/
def dual (ω : Conjugation W) : Conjugation (Module.Dual ℂ W) where
  toEquiv := ω.toEquiv.arrowCongr (starLinearEquiv ℂ)
  involutive φ := by
    ext v
    simp [ω.toEquiv_symm]

/-- Pointwise description of the dual conjugation. -/
@[simp]
theorem dual_toEquiv_apply (ω : Conjugation W) (φ : Module.Dual ℂ W) (v : W) :
    ω.dual.toEquiv φ v = star (φ (ω.toEquiv v)) := by
  simp only [dual, LinearEquiv.arrowCongr_apply, toEquiv_symm, starLinearEquiv_apply]

/-- A conjugation carries dual annihilators to dual annihilators of conjugated subspaces. -/
@[simp]
theorem map_dualAnnihilator (ω : Conjugation W) (U : Submodule ℂ W) :
    U.dualAnnihilator.map ω.dual.toEquiv.toLinearMap =
      (U.map ω.toEquiv.toLinearMap).dualAnnihilator := by
  ext φ
  rw [Submodule.mem_dualAnnihilator, Submodule.mem_map]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩ u hu
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hu
    have hψ' : ∀ w ∈ U, ψ w = 0 := (Submodule.mem_dualAnnihilator ψ).mp hψ
    -- `LinearEquiv.coe_toLinearMap` exposes the underlying functions (one rewrite per
    -- occurrence), so that the pointwise description `dual_toEquiv_apply` applies to the goal.
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, dual_toEquiv_apply,
      ω.apply_apply, hψ' v hv]
    exact star_zero _
  · intro h
    refine ⟨ω.dual.toEquiv φ,
      (Submodule.mem_dualAnnihilator (ω.dual.toEquiv φ)).mpr fun u hu => ?_, ?_⟩
    · have h0 : φ (ω.toEquiv u) = 0 :=
        h (ω.toEquiv u) (Submodule.mem_map.2 ⟨u, hu, rfl⟩)
      rw [dual_toEquiv_apply, h0]
      exact star_zero _
    · ext v
      exact congrArg (fun f => f v) (ω.dual.apply_apply φ)

end Conjugation

section Concrete

variable {V : Type u} [AddCommGroup V]

/-- The canonical complexification `ℂ ⊗[ℤ] V` of an integral module. -/
abbrev Complexification (V : Type u) [AddCommGroup V] :=
  TensorProduct ℤ ℂ V

/-- The canonical map from an integral module to its tensor-product complexification. -/
def complexificationMap : V →ₗ[ℤ] Complexification V :=
  (TensorProduct.mk ℤ ℂ V) 1

/-- The canonical map from an integral module to its complexification sends `v` to `1 ⊗ₜ v`. -/
theorem complexificationMap_apply (v : V) : complexificationMap v = (1 : ℂ) ⊗ₜ[ℤ] v := by
  unfold complexificationMap
  rfl

/-- The tensor-product complexification satisfies the abstract base-change interface. -/
theorem isBaseChange_complexificationMap :
    IsBaseChange ℂ (complexificationMap (V := V)) :=
  TensorProduct.isBaseChange ℤ V ℂ

/-- The integral-linear map underlying conjugation on the tensor-product complexification. -/
private noncomputable def concreteLatticeConjIntLinear :=
  TensorProduct.map (starRingEnd ℂ).toAddMonoidHom.toIntLinearMap
    (LinearMap.id : V →ₗ[ℤ] V)

/-- Lattice-induced conjugation on the tensor model `ℂ ⊗[ℤ] V`, acting by complex conjugation on
the scalar tensor factor and by the identity on the integral module. -/
noncomputable def concreteLatticeConj :
    Complexification V →ₛₗ[starRingEnd ℂ] Complexification V where
  toFun := concreteLatticeConjIntLinear
  map_add' := concreteLatticeConjIntLinear.map_add
  map_smul' c x := by
    refine TensorProduct.inductionOn x ?_ ?_
    · intro z v
      simp only [TensorProduct.smul_tmul']
      unfold concreteLatticeConjIntLinear
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
      simp [map_mul, TensorProduct.smul_tmul']
    · intro x y hx hy
      simp [map_add, hx, hy]

/-- Conjugation on the tensor model conjugates the scalar in a pure tensor. -/
@[simp]
theorem concreteLatticeConj_tmul (z : ℂ) (v : V) :
    concreteLatticeConj (V := V) (z ⊗ₜ[ℤ] v) = (starRingEnd ℂ z) ⊗ₜ[ℤ] v := by
  -- The tensor map is `ℤ`-linear while the bundled result is conjugate-linear over `ℂ`, so the
  -- public pure-tensor equation is the stable bridge between the two scalar interfaces.
  change concreteLatticeConjIntLinear (z ⊗ₜ[ℤ] v) = _
  unfold concreteLatticeConjIntLinear
  rw [TensorProduct.map_tmul]
  simp

/-- Conjugation on the tensor model fixes the image of the integral module. -/
@[simp]
theorem concreteLatticeConj_complexificationMap (v : V) :
    concreteLatticeConj (complexificationMap v) = complexificationMap v := by
  -- `Complexification V` has both the tensor-product and canonical integer-module instances;
  -- restating the goal as a pure tensor avoids exposing that harmless instance diamond.
  rw [complexificationMap_apply]
  simpa only [map_one] using concreteLatticeConj_tmul (V := V) 1 v

private theorem concreteLatticeConjIntLinear_comp :
    concreteLatticeConjIntLinear (V := V) ∘ₗ concreteLatticeConjIntLinear = LinearMap.id := by
  unfold concreteLatticeConjIntLinear
  rw [← TensorProduct.map_comp]
  have hstar : (starRingEnd ℂ).toAddMonoidHom.toIntLinearMap ∘ₗ
      (starRingEnd ℂ).toAddMonoidHom.toIntLinearMap = LinearMap.id := by
    ext z
    simp
  rw [hstar]
  exact TensorProduct.map_id

/-- Conjugation on the tensor model is involutive. -/
theorem concreteLatticeConj_involutive :
    Function.Involutive (concreteLatticeConj (V := V)) := by
  intro x
  exact LinearMap.congr_fun (concreteLatticeConjIntLinear_comp (V := V)) x

/-- Applying conjugation on the tensor model twice returns the original vector. -/
@[simp]
theorem concreteLatticeConj_apply_apply (x : Complexification V) :
    concreteLatticeConj (concreteLatticeConj x) = x :=
  concreteLatticeConj_involutive x

end Concrete

section Abstract

variable {V : Type u} {Vℂ : Type v}
variable [AddCommGroup V]
variable [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℂ : V →ₗ[ℤ] Vℂ}

/-- Lattice-induced conjugation on an abstract complex base-change model. -/
noncomputable def latticeConj (hℂ : IsBaseChange ℂ ιℂ) :
    Vℂ →ₛₗ[starRingEnd ℂ] Vℂ :=
  hℂ.equiv.toLinearMap.comp
    ((concreteLatticeConj (V := V)).comp hℂ.equiv.symm.toLinearMap)

/-- Abstract lattice-induced conjugation fixes the image of the integral module. -/
@[simp]
theorem latticeConj_ι (hℂ : IsBaseChange ℂ ιℂ) (v : V) :
    latticeConj hℂ (ιℂ v) = ιℂ v := by
  simp [latticeConj]

/-- Abstract lattice-induced conjugation is involutive. -/
theorem latticeConj_involutive (hℂ : IsBaseChange ℂ ιℂ) :
    Function.Involutive (latticeConj hℂ) := by
  intro x
  simp only [latticeConj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [hℂ.equiv.symm_apply_apply, concreteLatticeConj_involutive,
    hℂ.equiv.apply_symm_apply]

/-- Applying abstract lattice-induced conjugation twice returns the original vector. -/
@[simp]
theorem latticeConj_apply_apply (hℂ : IsBaseChange ℂ ιℂ) (x : Vℂ) :
    latticeConj hℂ (latticeConj hℂ x) = x :=
  latticeConj_involutive hℂ x

/-- Lattice-induced conjugation is the unique conjugate-linear map on an abstract complexification
that fixes every integral vector. -/
theorem latticeConj_unique (hℂ : IsBaseChange ℂ ιℂ)
    (c : Vℂ →ₛₗ[starRingEnd ℂ] Vℂ) (hc : ∀ v, c (ιℂ v) = ιℂ v) :
    c = latticeConj hℂ := by
  ext x
  induction x using hℂ.inductionOn with
  | tmul v => simp [hc]
  | smul z x hx => simp [hx]
  | add x y hx hy => simp [hx, hy]

/-- On the canonical tensor-product model, abstract lattice-induced conjugation is the concrete
tensor map. -/
theorem latticeConj_complexificationMap :
    latticeConj (isBaseChange_complexificationMap (V := V)) =
      concreteLatticeConj (V := V) :=
  (latticeConj_unique isBaseChange_complexificationMap concreteLatticeConj
    concreteLatticeConj_complexificationMap).symm

/-- Lattice-induced conjugation on an abstract complexification, bundled as a conjugation. -/
noncomputable def latticeConjugation (hℂ : IsBaseChange ℂ ιℂ) : Conjugation Vℂ where
  toEquiv := LinearEquiv.ofInvolutive (latticeConj hℂ) (latticeConj_involutive hℂ)
  involutive := latticeConj_involutive hℂ

/-- The equivalence underlying bundled lattice conjugation applies as `latticeConj`. -/
@[simp]
theorem latticeConjugation_toEquiv_apply (hℂ : IsBaseChange ℂ ιℂ) (x : Vℂ) :
    (latticeConjugation hℂ).toEquiv x = latticeConj hℂ x := by
  simp [latticeConjugation]

/-- The linear map underlying bundled lattice conjugation is `latticeConj`, bridging the bundled
spelling used by `HodgeStructureOn` and the bare spelling used by the base-change API. This is not
a `simp` lemma: rewriting with it discards the equivalence, and with it `simp`'s ability to see
that conjugating a subspace preserves `⊤`. -/
theorem latticeConjugation_toLinearMap (hℂ : IsBaseChange ℂ ιℂ) :
    (latticeConjugation hℂ).toEquiv.toLinearMap = latticeConj hℂ :=
  (rfl)

/-- Bundled lattice conjugation fixes the image of the integral module. -/
theorem latticeConjugation_toEquiv_ι (hℂ : IsBaseChange ℂ ιℂ) (v : V) :
    (latticeConjugation hℂ).toEquiv (ιℂ v) = ιℂ v := by
  simp

end Abstract

section IntegralMaps

universe u₁ v₁ u₂ v₂ u₃ v₃

variable {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃}
variable {W₁ : Type v₁} {W₂ : Type v₂} {W₃ : Type v₃}
variable [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
variable [AddCommGroup W₁] [Module ℂ W₁]
variable [AddCommGroup W₂] [Module ℂ W₂]
variable [AddCommGroup W₃] [Module ℂ W₃]
variable {ι₁ : V₁ →ₗ[ℤ] W₁} {ι₂ : V₂ →ₗ[ℤ] W₂} {ι₃ : V₃ →ₗ[ℤ] W₃}

/-- The complexification of an integral linear map between abstract complexification models. -/
noncomputable def integralMapToComplex (h₁ : IsBaseChange ℂ ι₁) (ι₂ : V₂ →ₗ[ℤ] W₂)
    (f : V₁ →ₗ[ℤ] V₂) : W₁ →ₗ[ℂ] W₂ :=
  h₁.lift (ι₂ ∘ₗ f)

/-- Complexification agrees with the target lattice map on integral vectors. -/
@[simp]
theorem integralMapToComplex_apply_ι (h₁ : IsBaseChange ℂ ι₁) (ι₂ : V₂ →ₗ[ℤ] W₂)
    (f : V₁ →ₗ[ℤ] V₂) (x : V₁) :
    integralMapToComplex h₁ ι₂ f (ι₁ x) = ι₂ (f x) :=
  h₁.lift_eq (ι₂ ∘ₗ f) x

/-- The integral structure map `φ ↦ integralMapToComplex h₁ ι₂ φ` of the space of complex-linear
maps between two complexifications: an integral linear map between the lattices extends
complex-linearly to the complexifications (`TauCeti.Hodge.homLatticeMap_apply`).

It is Mathlib's `IsBaseChange.linearMapLeftRightHom`, restated through
`AddMonoidHom.toIntLinearMap` so that both spaces of linear maps carry their canonical `ℤ`-module
structures: a space of linear maps also carries the `ℤ`-module structure of `LinearMap.module`,
which is equal but not reducibly defeq to the canonical one that the lattice API of this file is
stated for. -/
noncomputable def homLatticeMap (h₁ : IsBaseChange ℂ ι₁) (ι₂ : V₂ →ₗ[ℤ] W₂) :
    (V₁ →ₗ[ℤ] V₂) →ₗ[ℤ] (W₁ →ₗ[ℂ] W₂) :=
  (h₁.linearMapLeftRightHom ι₂).toAddMonoidHom.toIntLinearMap

/-- The structure map of a space of linear maps between complexifications sends an integral linear
map to its complexification. -/
@[simp]
theorem homLatticeMap_apply (h₁ : IsBaseChange ℂ ι₁) (ι₂ : V₂ →ₗ[ℤ] W₂) (f : V₁ →ₗ[ℤ] V₂) :
    homLatticeMap h₁ ι₂ f = integralMapToComplex h₁ ι₂ f :=
  h₁.algHom_ext _ _ fun x ↦ by simp [homLatticeMap]

/-- Complexification sends the identity integral map to the identity complex map. -/
@[simp]
theorem integralMapToComplex_id (h₁ : IsBaseChange ℂ ι₁) :
    integralMapToComplex h₁ ι₁ (LinearMap.id : V₁ →ₗ[ℤ] V₁) = LinearMap.id :=
  h₁.algHom_ext _ _ fun x ↦ by simp

/-- Complexification sends the zero integral map to the zero complex map. -/
@[simp]
theorem integralMapToComplex_zero (h₁ : IsBaseChange ℂ ι₁) (ι₂ : V₂ →ₗ[ℤ] W₂) :
    integralMapToComplex h₁ ι₂ (0 : V₁ →ₗ[ℤ] V₂) = 0 := by
  simpa only [homLatticeMap_apply] using map_zero (homLatticeMap h₁ ι₂)

/-- Complexification preserves addition of integral linear maps. -/
@[simp]
theorem integralMapToComplex_add (h₁ : IsBaseChange ℂ ι₁) (ι₂ : V₂ →ₗ[ℤ] W₂)
    (f g : V₁ →ₗ[ℤ] V₂) :
    integralMapToComplex h₁ ι₂ (f + g) =
      integralMapToComplex h₁ ι₂ f + integralMapToComplex h₁ ι₂ g := by
  simpa only [homLatticeMap_apply] using map_add (homLatticeMap h₁ ι₂) f g

/-- Complexification preserves negation of integral linear maps. -/
@[simp]
theorem integralMapToComplex_neg (h₁ : IsBaseChange ℂ ι₁) (ι₂ : V₂ →ₗ[ℤ] W₂)
    (f : V₁ →ₗ[ℤ] V₂) :
    integralMapToComplex h₁ ι₂ (-f) = -integralMapToComplex h₁ ι₂ f := by
  simpa only [homLatticeMap_apply] using map_neg (homLatticeMap h₁ ι₂) f

/-- Complexification preserves subtraction of integral linear maps. -/
@[simp]
theorem integralMapToComplex_sub (h₁ : IsBaseChange ℂ ι₁) (ι₂ : V₂ →ₗ[ℤ] W₂)
    (f g : V₁ →ₗ[ℤ] V₂) :
    integralMapToComplex h₁ ι₂ (f - g) =
      integralMapToComplex h₁ ι₂ f - integralMapToComplex h₁ ι₂ g := by
  simpa only [homLatticeMap_apply] using map_sub (homLatticeMap h₁ ι₂) f g

/-- Complexification preserves natural-number multiples of integral linear maps. -/
@[simp]
theorem integralMapToComplex_nsmul (h₁ : IsBaseChange ℂ ι₁) (ι₂ : V₂ →ₗ[ℤ] W₂) (k : ℕ)
    (f : V₁ →ₗ[ℤ] V₂) :
    integralMapToComplex h₁ ι₂ (k • f) = k • integralMapToComplex h₁ ι₂ f := by
  simpa only [homLatticeMap_apply] using map_nsmul (homLatticeMap h₁ ι₂) k f

/-- Complexification preserves integer multiples of integral linear maps. -/
@[simp]
theorem integralMapToComplex_zsmul (h₁ : IsBaseChange ℂ ι₁) (ι₂ : V₂ →ₗ[ℤ] W₂) (k : ℤ)
    (f : V₁ →ₗ[ℤ] V₂) :
    integralMapToComplex h₁ ι₂ (k • f) = k • integralMapToComplex h₁ ι₂ f := by
  simpa only [homLatticeMap_apply] using map_zsmul (homLatticeMap h₁ ι₂) k f

/-- Complexification preserves composition of integral linear maps. -/
theorem integralMapToComplex_comp (h₁ : IsBaseChange ℂ ι₁) (h₂ : IsBaseChange ℂ ι₂)
    (ι₃ : V₃ →ₗ[ℤ] W₃) (f : V₁ →ₗ[ℤ] V₂) (g : V₂ →ₗ[ℤ] V₃) :
    integralMapToComplex h₁ ι₃ (g ∘ₗ f) =
      integralMapToComplex h₂ ι₃ g ∘ₗ integralMapToComplex h₁ ι₂ f :=
  h₁.algHom_ext _ _ fun x ↦ by simp

/-- Complexification preserves injectivity of integral linear maps, because `ℂ` is flat over
`ℤ`. -/
theorem integralMapToComplex_injective (h₁ : IsBaseChange ℂ ι₁) (h₂ : IsBaseChange ℂ ι₂)
    {f : V₁ →ₗ[ℤ] V₂} (hf : Function.Injective f) :
    Function.Injective (integralMapToComplex h₁ ι₂ f) := by
  have hmodel : integralMapToComplex h₁ ι₂ f =
      h₂.equiv.toLinearMap ∘ₗ f.baseChange ℂ ∘ₗ h₁.equiv.symm.toLinearMap :=
    h₁.algHom_ext _ _ fun x ↦ by simp [h₁.equiv_symm_apply]
  rw [hmodel, LinearMap.coe_comp, LinearMap.coe_comp, LinearMap.baseChange_eq_lTensor]
  exact h₂.equiv.injective.comp
    ((Module.Flat.lTensor_preserves_injective_linearMap f hf).comp h₁.equiv.symm.injective)

/-- The complexification of an integral map commutes with lattice-induced conjugation. -/
@[simp]
theorem integralMapToComplex_commutes_conj (h₁ : IsBaseChange ℂ ι₁)
    (h₂ : IsBaseChange ℂ ι₂) (f : V₁ →ₗ[ℤ] V₂) (x : W₁) :
    integralMapToComplex h₁ ι₂ f (latticeConj h₁ x) =
      latticeConj h₂ (integralMapToComplex h₁ ι₂ f x) := by
  induction x using h₁.inductionOn with
  | tmul x => simp
  | smul z x hx => simp [hx]
  | add x y hx hy => simp [hx, hy]

end IntegralMaps

section Prod

variable {V : Type u} {Vℂ : Type v} [AddCommGroup V]
variable [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ}
variable {V' : Type*} {V'ℂ : Type*} [AddCommGroup V']
variable [AddCommGroup V'ℂ] [Module ℂ V'ℂ]
variable {ι'ℂ : V' →ₗ[ℤ] V'ℂ} (hℂ : IsBaseChange ℂ ιℂ) (h'ℂ : IsBaseChange ℂ ι'ℂ)

/-- A conjugation acting componentwise on a product carries a product subspace to the product of
the conjugate subspaces.

The hypothesis is what `TauCeti.Hodge.latticeConjugation_prodMap_toEquiv_apply` supplies for the
canonical conjugation of a product of complexifications. -/
theorem Conjugation.map_prod {W : Type*} {W' : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup W'] [Module ℂ W'] {ω : Conjugation W} {ω' : Conjugation W'}
    {Ω : Conjugation (W × W')}
    (hΩ : ∀ x : W × W', Ω.toEquiv x = (ω.toEquiv x.1, ω'.toEquiv x.2))
    (U : Submodule ℂ W) (U' : Submodule ℂ W') :
    (U.prod U').map Ω.toEquiv.toLinearMap =
      (U.map ω.toEquiv.toLinearMap).prod (U'.map ω'.toEquiv.toLinearMap) := by
  apply SetLike.coe_injective
  simpa only [Submodule.map_coe, Submodule.prod_coe, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, Prod.map_def, funext hΩ] using
    Set.prodMap_image_prod (ω.toEquiv : W → W) (ω'.toEquiv : W' → W') (U : Set W) (U' : Set W')

/-- Lattice conjugation acts componentwise on a product of complexifications. -/
@[simp]
theorem latticeConj_prodMap (x : Vℂ × V'ℂ) :
    latticeConj (IsBaseChange.prodMap ιℂ ι'ℂ hℂ h'ℂ) x =
      (latticeConj hℂ x.1, latticeConj h'ℂ x.2) := by
  induction x using (IsBaseChange.prodMap ιℂ ι'ℂ hℂ h'ℂ).inductionOn with
  | tmul x => rw [latticeConj_ι]; simp
  | smul z x hx => simp [hx]
  | add x y hx hy => simp [hx, hy]

/-- The bundled lattice conjugation of a product of complexifications acts componentwise. -/
theorem latticeConjugation_prodMap_toEquiv_apply (x : Vℂ × V'ℂ) :
    (latticeConjugation (IsBaseChange.prodMap ιℂ ι'ℂ hℂ h'ℂ)).toEquiv x =
      ((latticeConjugation hℂ).toEquiv x.1, (latticeConjugation h'ℂ).toEquiv x.2) := by
  simp [latticeConjugation_toEquiv_apply, latticeConj_prodMap hℂ h'ℂ]

/-- Conjugation of a product subspace is the product of the conjugate subspaces. -/
@[simp]
theorem map_latticeConj_prod (U : Submodule ℂ Vℂ) (U' : Submodule ℂ V'ℂ) :
    (U.prod U').map (latticeConj (IsBaseChange.prodMap ιℂ ι'ℂ hℂ h'ℂ)) =
      (U.map (latticeConj hℂ)).prod (U'.map (latticeConj h'ℂ)) := by
  simpa only [latticeConjugation_toLinearMap] using
    Conjugation.map_prod (latticeConjugation_prodMap_toEquiv_apply hℂ h'ℂ) U U'

end Prod

section TensorProduct

variable {V : Type u} {Vℂ : Type v} [AddCommGroup V]
variable [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ}
variable {V' : Type*} {V'ℂ : Type*} [AddCommGroup V']
variable [AddCommGroup V'ℂ] [Module ℂ V'ℂ] {ι'ℂ : V' →ₗ[ℤ] V'ℂ}

variable (ιℂ ι'ℂ) in
/-- The integral structure map `v ⊗ v' ↦ ιℂ v ⊗ ι'ℂ v'` of a tensor product of two
complexifications.

It is the map of `IsBaseChange.tensorProduct`, restated through `AddMonoidHom.toIntLinearMap` so
that both sides carry their canonical `ℤ`-module structures: a tensor product also carries the
`ℤ`-module structure induced from a factor, which is equal but not reducibly defeq to the
canonical one that the lattice API of this file is stated for. -/
noncomputable def tensorLatticeMap : V ⊗[ℤ] V' →ₗ[ℤ] Vℂ ⊗[ℂ] V'ℂ :=
  (TensorProduct.mapOfCompatibleSMul ℂ ℤ ℤ Vℂ V'ℂ ∘ₗ
    TensorProduct.map ιℂ ι'ℂ).toAddMonoidHom.toIntLinearMap

/-- The structure map of a tensor product of complexifications on a pure tensor. -/
@[simp]
theorem tensorLatticeMap_tmul (v : V) (v' : V') :
    tensorLatticeMap ιℂ ι'ℂ (v ⊗ₜ v') = ιℂ v ⊗ₜ[ℂ] ι'ℂ v' :=
  (rfl)

/-- The tensor product of two complexifications is a complexification of the tensor product of
the two lattices. -/
theorem isBaseChange_tensorLatticeMap (hℂ : IsBaseChange ℂ ιℂ) (h'ℂ : IsBaseChange ℂ ι'ℂ) :
    IsBaseChange ℂ (tensorLatticeMap ιℂ ι'ℂ) :=
  hℂ.tensorProduct h'ℂ

/-- A flat tensor product lattice embeds in the tensor product of its complexifications. -/
theorem tensorLatticeMap_injective [Module.Flat ℤ (V ⊗[ℤ] V')]
    (hℂ : IsBaseChange ℂ ιℂ)
    (h'ℂ : IsBaseChange ℂ ι'ℂ) : Function.Injective (tensorLatticeMap ιℂ ι'ℂ) :=
  (isBaseChange_tensorLatticeMap hℂ h'ℂ).injective_of_flat

/-- Lattice conjugation of a tensor product of complexifications conjugates both factors of a
pure tensor. -/
@[simp]
theorem latticeConj_tensorLatticeMap_tmul (hℂ : IsBaseChange ℂ ιℂ) (h'ℂ : IsBaseChange ℂ ι'ℂ)
    (x : Vℂ) (y : V'ℂ) :
    latticeConj (isBaseChange_tensorLatticeMap hℂ h'ℂ) (x ⊗ₜ[ℂ] y) =
      latticeConj hℂ x ⊗ₜ[ℂ] latticeConj h'ℂ y := by
  induction x using hℂ.inductionOn with
  | tmul v =>
    induction y using h'ℂ.inductionOn with
    | tmul w => simpa using latticeConj_ι (isBaseChange_tensorLatticeMap hℂ h'ℂ) (v ⊗ₜ w)
    | smul z y hy => simp [TensorProduct.tmul_smul, hy]
    | add y y' hy hy' => simp [TensorProduct.tmul_add, hy, hy']
  | smul z x hx => simp [← TensorProduct.smul_tmul', hx]
  | add x x' hx hx' => simp [TensorProduct.add_tmul, hx, hx']

/-- The lattice conjugation of a tensor product of complexifications is the tensor product of the
two lattice conjugations. -/
theorem latticeConjugation_tensorProduct (hℂ : IsBaseChange ℂ ιℂ) (h'ℂ : IsBaseChange ℂ ι'ℂ) :
    latticeConjugation (isBaseChange_tensorLatticeMap hℂ h'ℂ) =
      (latticeConjugation hℂ).tensorProduct (latticeConjugation h'ℂ) := by
  ext x
  induction x with
  | tmul x y =>
    rw [latticeConjugation_toEquiv_apply, Conjugation.tensorProduct_toEquiv_tmul,
      latticeConj_tensorLatticeMap_tmul, latticeConjugation_toEquiv_apply,
      latticeConjugation_toEquiv_apply]
  | add x y hx hy => simp_all

end TensorProduct

section Dual

variable {V : Type u} {Vℂ : Type v} [AddCommGroup V]
variable [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ}

section BaseChange

variable {A VA : Type*} [CommRing A] [AddCommGroup VA] [Module A VA]
variable {ιA : V →ₗ[ℤ] VA}

/-- The integral structure map `f ↦ (ιA v ↦ f v)` of the dual of a base change of a lattice, for
instance of its rationalification or its complexification: an integral functional on the lattice
extends linearly to the base change.

It is Mathlib's `IsBaseChange.toDual`, restated through `AddMonoidHom.toIntLinearMap` so that the
dual space carries its canonical `ℤ`-module structure: the space of `A`-linear functionals also
carries the `ℤ`-module structure of `LinearMap.module`, which is equal but not reducibly defeq to
the canonical one that the lattice API of this file is stated for. -/
noncomputable def dualLatticeMap (hA : IsBaseChange A ιA) :
    Module.Dual ℤ V →ₗ[ℤ] Module.Dual A VA :=
  hA.toDual.toAddMonoidHom.toIntLinearMap

/-- The extension of an integral functional takes the given integer values on integral vectors. -/
@[simp]
theorem dualLatticeMap_apply_ι (hA : IsBaseChange A ιA) (f : Module.Dual ℤ V) (v : V) :
    dualLatticeMap hA f (ιA v) = (f v : A) := by
  simp [dualLatticeMap, IsBaseChange.toDual_comp_apply]

/-- The dual of a base change of a finite free lattice is a base change of the dual lattice. For
`ℚ` and `ℂ`: the dual of a rationalification, or of a complexification, is one of the dual
lattice. -/
theorem isBaseChange_dualLatticeMap [Module.Free ℤ V] [Module.Finite ℤ V]
    (hA : IsBaseChange A ιA) : IsBaseChange A (dualLatticeMap hA) :=
  hA.dual

end BaseChange

/-- The twisted transpose of the lattice conjugation fixes the extension of every integral
functional. -/
theorem dual_latticeConjugation_toEquiv_dualLatticeMap (hℂ : IsBaseChange ℂ ιℂ)
    (f : Module.Dual ℤ V) :
    (latticeConjugation hℂ).dual.toEquiv (dualLatticeMap hℂ f) = dualLatticeMap hℂ f :=
  hℂ.algHom_ext _ _ fun v ↦ by simp [star_intCast]

variable [Module.Free ℤ V] [Module.Finite ℤ V]

/-- Lattice conjugation on the complex dual of a complexification is the twisted transpose of the
lattice conjugation: it conjugates the value of a functional at the conjugate vector. -/
@[simp]
theorem latticeConj_dualLatticeMap_apply (hℂ : IsBaseChange ℂ ιℂ) (φ : Module.Dual ℂ Vℂ)
    (x : Vℂ) :
    latticeConj (isBaseChange_dualLatticeMap hℂ) φ x = star (φ (latticeConj hℂ x)) := by
  rw [← latticeConj_unique (isBaseChange_dualLatticeMap hℂ)
    (latticeConjugation hℂ).dual.toEquiv.toLinearMap
    (dual_latticeConjugation_toEquiv_dualLatticeMap hℂ)]
  simp

/-- The lattice conjugation of the complex dual of a complexification is the twisted transpose of
the lattice conjugation. -/
theorem latticeConjugation_dual (hℂ : IsBaseChange ℂ ιℂ) :
    latticeConjugation (isBaseChange_dualLatticeMap hℂ) = (latticeConjugation hℂ).dual := by
  ext φ x
  simp

variable {V' : Type*} {V'ℂ : Type*} [AddCommGroup V']
variable [AddCommGroup V'ℂ] [Module ℂ V'ℂ] {ι'ℂ : V' →ₗ[ℤ] V'ℂ}

/-- Complexifying the transpose of an integral linear map gives the transpose of its
complexification. -/
@[simp]
theorem integralMapToComplex_dualMap (h'ℂ : IsBaseChange ℂ ι'ℂ) (hℂ : IsBaseChange ℂ ιℂ)
    (f : V' →ₗ[ℤ] V) :
    integralMapToComplex (isBaseChange_dualLatticeMap hℂ) (dualLatticeMap h'ℂ) f.dualMap =
      (integralMapToComplex h'ℂ ιℂ f).dualMap := by
  refine (isBaseChange_dualLatticeMap hℂ).algHom_ext _ _ fun φ ↦ ?_
  rw [integralMapToComplex_apply_ι]
  refine h'ℂ.algHom_ext _ _ fun v ↦ ?_
  rw [LinearMap.dualMap_apply, integralMapToComplex_apply_ι, dualLatticeMap_apply_ι,
    dualLatticeMap_apply_ι, LinearMap.dualMap_apply]

end Dual

section InternalHom

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

variable {V₁ : Type u₁} {V₂ : Type u₂} {W₁ : Type v₁} {W₂ : Type v₂}
variable [AddCommGroup V₁] [AddCommGroup V₂]
variable [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
variable {ι₁ : V₁ →ₗ[ℤ] W₁} {ι₂ : V₂ →ₗ[ℤ] W₂}

variable [Module.Free ℤ V₁] [Module.Finite ℤ V₁]

/-- The space of complex-linear maps between two complexifications is a complexification of the
space of integral linear maps between the lattices, when the source lattice is finite free. -/
theorem isBaseChange_homLatticeMap (h₁ : IsBaseChange ℂ ι₁) (h₂ : IsBaseChange ℂ ι₂) :
    IsBaseChange ℂ (homLatticeMap h₁ ι₂) :=
  h₁.linearMapLeftRight h₂

/-- Complexifying the integral contraction `V* ⊗ W → Hom(V, W)` gives the complex
contraction between the complexifications. -/
@[simp]
theorem integralMapToComplex_dualTensorHom (h₁ : IsBaseChange ℂ ι₁)
    (h₂ : IsBaseChange ℂ ι₂) :
    integralMapToComplex
      (isBaseChange_tensorLatticeMap (isBaseChange_dualLatticeMap h₁) h₂)
      (homLatticeMap h₁ ι₂)
      (dualTensorHom ℤ V₁ V₂).toAddMonoidHom.toIntLinearMap = dualTensorHom ℂ W₁ W₂ := by
  refine (isBaseChange_tensorLatticeMap (isBaseChange_dualLatticeMap h₁) h₂).algHom_ext
    _ _ fun z ↦ ?_
  rw [integralMapToComplex_apply_ι]
  induction z using TensorProduct.inductionOn with
  | tmul φ y =>
      refine h₁.algHom_ext _ _ fun x ↦ ?_
      simp [homLatticeMap_apply, integralMapToComplex_apply_ι, dualTensorHom_apply,
        dualLatticeMap_apply_ι, Int.cast_smul_eq_zsmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Complexifying the inverse integral contraction gives the inverse complex contraction. -/
@[simp]
theorem integralMapToComplex_dualTensorHomEquiv_symm [Module.Finite ℂ W₁] (h₁ : IsBaseChange ℂ ι₁)
    (h₂ : IsBaseChange ℂ ι₂) :
    integralMapToComplex (isBaseChange_homLatticeMap h₁ h₂)
      (tensorLatticeMap (dualLatticeMap h₁) ι₂)
      (dualTensorHomEquiv ℤ V₁ V₂).symm.toLinearMap.toAddMonoidHom.toIntLinearMap =
        (dualTensorHomEquiv ℂ W₁ W₂).symm.toLinearMap := by
  refine (isBaseChange_homLatticeMap h₁ h₂).algHom_ext _ _ fun φ ↦ ?_
  apply (dualTensorHomEquiv ℂ W₁ W₂).injective
  rw [integralMapToComplex_apply_ι, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  have h := congr($(integralMapToComplex_dualTensorHom h₁ h₂)
    (tensorLatticeMap (dualLatticeMap h₁) ι₂ ((dualTensorHomEquiv ℤ V₁ V₂).symm φ)))
  rw [integralMapToComplex_apply_ι] at h
  rw [← toLinearMap_dualTensorHomEquiv (R := ℂ)] at h
  simpa only [AddMonoidHom.coe_toIntLinearMap, LinearMap.toAddMonoidHom_coe,
    dualTensorHom_dualTensorHomEquiv_symm, LinearEquiv.coe_toLinearMap] using h.symm

/-- Lattice conjugation on the space of complex-linear maps between two complexifications
conjugates the input and the output of a map. -/
theorem latticeConj_homLatticeMap_apply (h₁ : IsBaseChange ℂ ι₁) (h₂ : IsBaseChange ℂ ι₂)
    (φ : W₁ →ₗ[ℂ] W₂) (x : W₁) :
    latticeConj (isBaseChange_homLatticeMap h₁ h₂) φ x =
      latticeConj h₂ (φ (latticeConj h₁ x)) := by
  rw [← latticeConj_unique (isBaseChange_homLatticeMap h₁ h₂)
    ((latticeConjugation h₁).internalHom (latticeConjugation h₂)).toEquiv.toLinearMap
    fun f ↦ ?_]
  · simp
  · rw [homLatticeMap_apply, LinearEquiv.coe_toLinearMap,
      Conjugation.internalHom_toEquiv_eq_self_iff]
    simp [integralMapToComplex_commutes_conj h₁ h₂]

/-- The lattice conjugation of the space of complex-linear maps between two complexifications is
the internal-hom conjugation of the two lattice conjugations. -/
theorem latticeConjugation_internalHom (h₁ : IsBaseChange ℂ ι₁) (h₂ : IsBaseChange ℂ ι₂) :
    latticeConjugation (isBaseChange_homLatticeMap h₁ h₂) =
      (latticeConjugation h₁).internalHom (latticeConjugation h₂) := by
  ext φ x
  simp [latticeConj_homLatticeMap_apply h₁ h₂]

variable {V₃ : Type u₃} {V₄ : Type u₄} {W₃ : Type v₃} {W₄ : Type v₄}
variable [AddCommGroup V₃] [AddCommGroup V₄]
variable [AddCommGroup W₃] [Module ℂ W₃] [AddCommGroup W₄] [Module ℂ W₄]
variable {ι₃ : V₃ →ₗ[ℤ] W₃}

/-- Complexifying the map `φ ↦ g ∘ φ ∘ f` of pre- and post-composition by integral linear maps
gives pre- and post-composition by their complexifications. -/
theorem integralMapToComplex_lcomp_comp_llcomp (h₁ : IsBaseChange ℂ ι₁)
    (h₂ : IsBaseChange ℂ ι₂) (h₃ : IsBaseChange ℂ ι₃) (ι₄ : V₄ →ₗ[ℤ] W₄)
    (f : V₃ →ₗ[ℤ] V₁) (g : V₂ →ₗ[ℤ] V₄) :
    integralMapToComplex (isBaseChange_homLatticeMap h₁ h₂) (homLatticeMap h₃ ι₄)
        (LinearMap.lcomp ℤ V₄ f ∘ₗ LinearMap.llcomp ℤ V₁ V₂ V₄ g) =
      LinearMap.lcomp ℂ W₄ (integralMapToComplex h₃ ι₁ f) ∘ₗ
        LinearMap.llcomp ℂ W₁ W₂ W₄ (integralMapToComplex h₂ ι₄ g) := by
  refine (isBaseChange_homLatticeMap h₁ h₂).algHom_ext _ _ fun φ ↦ ?_
  rw [integralMapToComplex_apply_ι]
  simp [LinearMap.lcomp_apply', LinearMap.llcomp_apply', integralMapToComplex_comp h₃ h₁,
    integralMapToComplex_comp h₁ h₂]

end InternalHom

end TauCeti.Hodge
