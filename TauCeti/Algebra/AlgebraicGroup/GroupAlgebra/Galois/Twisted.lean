/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Invariants
public import TauCeti.GroupTheory.CrossedCocycle.Basic
import Mathlib.RingTheory.Jacobson.Ring
import TauCeti.RepresentationTheory.GaloisDescent.Injective
import TauCeti.RepresentationTheory.GaloisDescent.Span
import TauCeti.RingTheory.Invariant.FiniteType
import TauCeti.RingTheory.Invariant.Free

/-!
# Group algebras twisted by a crossed cocycle

Let `L/k` be a field extension and let `M` be an abelian group with an integral representation
`rho` of `Γ = L ≃ₐ[k] L`. The group `Γ` acts on the `L`-points `Multiplicative M →* Lˣ` of the
diagonalizable group `D(M)` by `(σ • t)(m) = σ (t (σ⁻¹ m))`. A crossed cocycle `c` for this action
satisfies `c (σ * τ) = c σ * σ • c τ`. It twists the simultaneous action of
`TauCeti.GaloisDescent.groupAlgebraAction` on `L[Multiplicative M]`:

```text
σ ⋆ (a X^m) = σ(a) c_σ(σ m) X^(σ m).
```

For the unit cocycle this is `groupAlgebraAction rho`, and the fixed `k`-subalgebra is
`groupAlgebraInvariants rho`. This file proves for every crossed cocycle the two results that
`Galois/BaseChange.lean` and `Galois/FiniteType.lean` prove for the unit cocycle. Over a finite
Galois extension, the scalar extension of the fixed subalgebra to `L` is `L[Multiplicative M]`.
When `L/k` is of finite type and `M` is finitely generated, the fixed subalgebra is of finite type
over `k`.

This file does not prove that the spectrum of the fixed subalgebra is a torsor under the group
of multiplicative type with coordinate algebra `groupAlgebraInvariants rho`.

## Main declarations

* `TauCeti.GaloisDescent.diagonalizablePointsAction`: the action of `Γ` on the `L`-points of
  `D(M)`.
* `TauCeti.GaloisDescent.twistedGroupAlgebraAction`: the twisted action on `L[Multiplicative M]`,
  equal to `groupAlgebraAction` for the unit cocycle
  (`TauCeti.GaloisDescent.twistedGroupAlgebraAction_one`).
* `TauCeti.GaloisDescent.twistedGroupAlgebraInvariants`: its fixed `k`-subalgebra, equal to
  `groupAlgebraInvariants` for the unit cocycle
  (`TauCeti.GaloisDescent.twistedGroupAlgebraInvariants_one`).
* `TauCeti.GaloisDescent.twistedGroupAlgebraInvariantsBaseChangeEquiv`: its scalar extension to
  `L` is `L[Multiplicative M]`.
* `TauCeti.GaloisDescent.instFiniteTypeTwistedGroupAlgebraInvariants`: it is of finite type.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.23 and Appendix A.64.
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, III.1.
-/

public section

open scoped TensorProduct

namespace TauCeti.GaloisDescent

universe u_k u_L u_M

variable {k : Type u_k} {L : Type u_L} {M : Type u_M}
variable [Field k] [Field L] [Algebra k L] [AddCommGroup M]

/-- The action of `L ≃ₐ[k] L` on the `L`-points `Multiplicative M →* Lˣ` of the diagonalizable
group `D(M)`: `(σ • t)(m) = σ (t (σ⁻¹ m))`, with `σ⁻¹` acting on `m` through `rho`. -/
noncomputable def diagonalizablePointsAction (rho : Representation ℤ (L ≃ₐ[k] L) M) :
    (L ≃ₐ[k] L) →* MulAut (Multiplicative M →* Lˣ) where
  toFun σ := (rho.toMulAut σ).monoidHomCongrLeft.trans
    (MulEquiv.monoidHomCongrRight (Units.mapEquiv σ.toMulEquiv))
  map_one' := by ext t m; simp [MulAut.one_def]
  map_mul' σ τ := by ext t m; simp [MulAut.mul_def]

/-- The value of `σ • t` at `m` is `σ (t (σ⁻¹ m))`. -/
@[simp]
theorem coe_diagonalizablePointsAction_apply (rho : Representation ℤ (L ≃ₐ[k] L) M)
    (σ : L ≃ₐ[k] L) (t : Multiplicative M →* Lˣ) (m : Multiplicative M) :
    (diagonalizablePointsAction rho σ t m : L) = σ (t (.ofAdd (rho σ⁻¹ m.toAdd)) : L) := by
  simp [diagonalizablePointsAction]

variable {rho : Representation ℤ (L ≃ₐ[k] L) M}

/-- The monomial part `X^m ↦ c_σ(σ m) X^(σ m)` of the twisted action. -/
private noncomputable def twistedMonomial
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) (diagonalizablePointsAction rho))
    (σ : L ≃ₐ[k] L) : Multiplicative M →* MonoidAlgebra L (Multiplicative M) where
  toFun m := MonoidAlgebra.single (.ofAdd (rho σ m.toAdd)) (c σ (.ofAdd (rho σ m.toAdd)) : L)
  map_one' := by simp [MonoidAlgebra.one_def]
  map_mul' m n := by
    simp only [MonoidAlgebra.single_mul_single, toAdd_mul, map_add, ofAdd_add, map_mul,
      Units.val_mul]

/-- One twisted automorphism, as a `k`-algebra map. -/
private noncomputable def twistedHom
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) (diagonalizablePointsAction rho))
    (σ : L ≃ₐ[k] L) :
    MonoidAlgebra L (Multiplicative M) →ₐ[k] MonoidAlgebra L (Multiplicative M) :=
  MonoidAlgebra.liftNCAlgHom (MonoidAlgebra.singleOneAlgHom.comp (σ : L →ₐ[k] L))
    (twistedMonomial c σ) fun _ _ ↦ Commute.all _ _

private theorem twistedHom_single
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) (diagonalizablePointsAction rho))
    (σ : L ≃ₐ[k] L) (m : Multiplicative M) (a : L) :
    twistedHom c σ (MonoidAlgebra.single m a) =
      MonoidAlgebra.single (.ofAdd (rho σ m.toAdd)) (σ a * c σ (.ofAdd (rho σ m.toAdd))) := by
  simp [twistedHom, twistedMonomial, MonoidAlgebra.single_mul_single]

private theorem twistedHom_one
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) (diagonalizablePointsAction rho)) :
    twistedHom c 1 = AlgHom.id k _ := by
  refine AlgHom.ext fun x ↦ ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m a => simp [twistedHom_single, c.apply_one]

private theorem twistedHom_mul
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) (diagonalizablePointsAction rho))
    (σ τ : L ≃ₐ[k] L) :
    twistedHom c (σ * τ) = (twistedHom c σ).comp (twistedHom c τ) := by
  refine AlgHom.ext fun x ↦ ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m a =>
    have hm : rho σ⁻¹ (rho (σ * τ) m.toAdd) = rho τ m.toAdd := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_left]
    have hστ : rho σ (rho τ m.toAdd) = rho (σ * τ) m.toAdd := by
      rw [map_mul, mul_apply_eq_comp]
    -- The cocycle identity at `σ τ m`, where `σ⁻¹ (σ τ m) = τ m`.
    have h := congrArg Units.val (DFunLike.congr_fun (c.apply_mul σ τ)
      (.ofAdd (rho (σ * τ) m.toAdd)))
    rw [MonoidHom.mul_apply, Units.val_mul, coe_diagonalizablePointsAction_apply, toAdd_ofAdd,
      hm] at h
    rw [AlgHom.comp_apply, twistedHom_single, twistedHom_single, twistedHom_single,
      toAdd_ofAdd, hστ, h, map_mul σ (τ a), AlgEquiv.mul_apply]
    congr 1
    ring

/-- The action of `L ≃ₐ[k] L` on `L[Multiplicative M]` twisted by the crossed cocycle `c`:
`σ ⋆ (a X^m) = σ(a) c_σ(σ m) X^(σ m)` (`twistedGroupAlgebraAction_single`). -/
noncomputable def twistedGroupAlgebraAction
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) (diagonalizablePointsAction rho)) :
    (L ≃ₐ[k] L) →* (MonoidAlgebra L (Multiplicative M) ≃ₐ[k]
      MonoidAlgebra L (Multiplicative M)) where
  toFun σ := AlgEquiv.ofAlgHom (twistedHom c σ) (twistedHom c σ⁻¹)
    (by rw [← twistedHom_mul, mul_inv_cancel, twistedHom_one])
    (by rw [← twistedHom_mul, inv_mul_cancel, twistedHom_one])
  map_one' := AlgEquiv.ext fun x ↦ DFunLike.congr_fun (twistedHom_one c) x
  map_mul' σ τ := AlgEquiv.ext fun x ↦ DFunLike.congr_fun (twistedHom_mul c σ τ) x

/-- The twisted action on a monomial. -/
@[simp]
theorem twistedGroupAlgebraAction_single
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) (diagonalizablePointsAction rho))
    (σ : L ≃ₐ[k] L) (m : Multiplicative M) (a : L) :
    twistedGroupAlgebraAction c σ (MonoidAlgebra.single m a) =
      MonoidAlgebra.single (.ofAdd (rho σ m.toAdd)) (σ a * c σ (.ofAdd (rho σ m.toAdd))) :=
  twistedHom_single c σ m a

/-- The twisted action is semilinear over `L`: scalars are moved by the same automorphism. -/
@[simp]
theorem twistedGroupAlgebraAction_smul
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) (diagonalizablePointsAction rho))
    (σ : L ≃ₐ[k] L) (a : L) (x : MonoidAlgebra L (Multiplicative M)) :
    twistedGroupAlgebraAction c σ (a • x) = σ a • twistedGroupAlgebraAction c σ x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [smul_zero, map_zero]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | single m b => simp [MonoidAlgebra.smul_single, mul_assoc]

/-- For the unit cocycle, the twisted action is the simultaneous action `groupAlgebraAction`. -/
theorem twistedGroupAlgebraAction_one :
    twistedGroupAlgebraAction
        (1 : CrossedCocycle (H := Multiplicative M →* Lˣ) (diagonalizablePointsAction rho)) =
      groupAlgebraAction rho := by
  refine MonoidHom.ext fun σ ↦ AlgEquiv.ext fun x ↦ ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m a => simp

/-- The fixed `k`-subalgebra of `L[Multiplicative M]` for the action twisted by `c`. -/
noncomputable def twistedGroupAlgebraInvariants
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) (diagonalizablePointsAction rho)) :
    Subalgebra k (MonoidAlgebra L (Multiplicative M)) where
  carrier := {x | ∀ σ, twistedGroupAlgebraAction c σ x = x}
  mul_mem' hx hy σ := by rw [map_mul, hx σ, hy σ]
  add_mem' hx hy σ := by rw [map_add, hx σ, hy σ]
  algebraMap_mem' a σ := (twistedGroupAlgebraAction c σ).commutes a

/-- Membership in the twisted invariants means being fixed by every twisted automorphism. -/
@[simp]
theorem mem_twistedGroupAlgebraInvariants_iff
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) (diagonalizablePointsAction rho))
    (x : MonoidAlgebra L (Multiplicative M)) :
    x ∈ twistedGroupAlgebraInvariants c ↔ ∀ σ, twistedGroupAlgebraAction c σ x = x :=
  Iff.rfl

/-- For the unit cocycle, the twisted invariants are `groupAlgebraInvariants`. -/
theorem twistedGroupAlgebraInvariants_one :
    twistedGroupAlgebraInvariants
        (1 : CrossedCocycle (H := Multiplicative M →* Lˣ) (diagonalizablePointsAction rho)) =
      groupAlgebraInvariants rho := by
  ext x
  simp [twistedGroupAlgebraAction_one]

/-- The twisted action as a `k`-linear representation. -/
private noncomputable def twistedGroupAlgebraRep
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) (diagonalizablePointsAction rho)) :
    Representation k (L ≃ₐ[k] L) (MonoidAlgebra L (Multiplicative M)) where
  toFun σ := (twistedGroupAlgebraAction c σ).toLinearMap
  map_one' := by ext x; simp
  map_mul' _ _ := by ext x; simp

private theorem twistedGroupAlgebraRep_apply
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) (diagonalizablePointsAction rho))
    (σ : L ≃ₐ[k] L)
    (x : MonoidAlgebra L (Multiplicative M)) :
    twistedGroupAlgebraRep c σ x = twistedGroupAlgebraAction c σ x := by
  simp [twistedGroupAlgebraRep]

/-- Scalar extension of the inclusion of the twisted invariants is surjective when the
automorphism group of `L/k` is finite. -/
theorem liftEquiv_twistedGroupAlgebraInvariants_surjective [Finite (L ≃ₐ[k] L)]
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) (diagonalizablePointsAction rho)) :
    Function.Surjective
      (AlgHom.liftEquiv k L (twistedGroupAlgebraInvariants c)
        (MonoidAlgebra L (Multiplicative M)) (twistedGroupAlgebraInvariants c).val) := by
  have hspan : Submodule.span L (twistedGroupAlgebraInvariants c :
      Set (MonoidAlgebra L (Multiplicative M))) = ⊤ := by
    have hinv : ((twistedGroupAlgebraRep c).invariants :
        Set (MonoidAlgebra L (Multiplicative M))) = twistedGroupAlgebraInvariants c := by
      ext x
      simp [Representation.mem_invariants, twistedGroupAlgebraRep_apply]
    rw [← hinv]
    exact span_invariants_eq_top (ρ := twistedGroupAlgebraRep c) fun σ a x ↦ by
      rw [AlgEquiv.smul_def, twistedGroupAlgebraRep_apply, twistedGroupAlgebraRep_apply,
        twistedGroupAlgebraAction_smul]
  let f := AlgHom.liftEquiv k L (twistedGroupAlgebraInvariants c)
    (MonoidAlgebra L (Multiplicative M)) (twistedGroupAlgebraInvariants c).val
  apply (LinearMap.range_eq_top (f := f.toLinearMap)).mp
  apply top_unique
  rw [← hspan, Submodule.span_le]
  intro x hx
  exact ⟨1 ⊗ₜ[k] (⟨x, hx⟩ : twistedGroupAlgebraInvariants c), by simp [f]⟩

/-- The twisted invariants are the fixed-point subalgebra of the twisted action, seen as a
multiplicative semiring action. -/
private theorem twistedGroupAlgebraInvariants_eq_fixedPoints
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) (diagonalizablePointsAction rho)) :
    letI : SMul (L ≃ₐ[k] L) (MonoidAlgebra L (Multiplicative M)) :=
      ⟨fun σ x ↦ twistedGroupAlgebraAction c σ x⟩
    letI := MulSemiringAction.compHom (MonoidAlgebra L (Multiplicative M))
      (twistedGroupAlgebraAction c)
    haveI : SMulCommClass (L ≃ₐ[k] L) k (MonoidAlgebra L (Multiplicative M)) :=
      ⟨fun σ r x ↦ map_smul (twistedGroupAlgebraAction c σ) r x⟩
    twistedGroupAlgebraInvariants c =
      FixedPoints.subalgebra k (MonoidAlgebra L (Multiplicative M)) (L ≃ₐ[k] L) :=
  Subalgebra.ext fun _ ↦ Iff.rfl

/-- `L[Multiplicative M]` is finite as a module over the twisted invariants when the
automorphism group of `L/k` is finite. -/
instance instModuleFiniteTwistedGroupAlgebraInvariantsMonoidAlgebra [Finite (L ≃ₐ[k] L)]
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) (diagonalizablePointsAction rho)) :
    Module.Finite (twistedGroupAlgebraInvariants c) (MonoidAlgebra L (Multiplicative M)) := by
  let _ : SMul (L ≃ₐ[k] L) (MonoidAlgebra L (Multiplicative M)) :=
    ⟨fun σ x ↦ twistedGroupAlgebraAction c σ x⟩
  let _ := MulSemiringAction.compHom (MonoidAlgebra L (Multiplicative M))
    (twistedGroupAlgebraAction c)
  have : SMulCommClass (L ≃ₐ[k] L) k (MonoidAlgebra L (Multiplicative M)) :=
    ⟨fun σ r x ↦ map_smul (twistedGroupAlgebraAction c σ) r x⟩
  rw [twistedGroupAlgebraInvariants_eq_fixedPoints]
  -- The action is free on the spectrum: a nontrivial automorphism moves some scalar `a`, and the
  -- displacement `σ a - a` of that scalar is a unit of the group algebra.
  refine TauCeti.MulSemiringAction.moduleFinite (G := L ≃ₐ[k] L) fun σ hσ ↦ ?_
  obtain ⟨a, ha⟩ : ∃ a : L, σ a ≠ a := by
    by_contra! h
    exact hσ (AlgEquiv.ext h)
  have hsub : twistedGroupAlgebraAction c σ (algebraMap L (MonoidAlgebra L (Multiplicative M)) a)
      - algebraMap L _ a = algebraMap L _ (σ a - a) := by
    simp only [Algebra.algebraMap_eq_smul_one, twistedGroupAlgebraAction_smul, map_one, sub_smul]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨_, hsub⟩)
    ((sub_ne_zero.mpr ha).isUnit.map _)

/-- For a field extension of finite type and a finitely generated `M`, the twisted invariants
are of finite type over `k`. -/
instance instFiniteTypeTwistedGroupAlgebraInvariants [Algebra.FiniteType k L]
    [Module.Finite ℤ M]
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) (diagonalizablePointsAction rho)) :
    Algebra.FiniteType k (twistedGroupAlgebraInvariants c) := by
  -- By Zariski's lemma `L/k` is finite, so its automorphism group is finite.
  have : Module.Finite k L := finite_of_finite_type_of_isJacobsonRing k L
  have : AddGroup.FG M := Module.Finite.iff_addGroup_fg.mp inferInstance
  have : Group.FG (Multiplicative M) := AddGroup.fg_iff_mul_fg.mp inferInstance
  have : Algebra.FiniteType k (MonoidAlgebra L (Multiplicative M)) :=
    Algebra.FiniteType.trans (R := k) (S := L) inferInstance inferInstance
  let _ : SMul (L ≃ₐ[k] L) (MonoidAlgebra L (Multiplicative M)) :=
    ⟨fun σ x ↦ twistedGroupAlgebraAction c σ x⟩
  let _ := MulSemiringAction.compHom (MonoidAlgebra L (Multiplicative M))
    (twistedGroupAlgebraAction c)
  have : SMulCommClass (L ≃ₐ[k] L) k (MonoidAlgebra L (Multiplicative M)) :=
    ⟨fun σ r x ↦ map_smul (twistedGroupAlgebraAction c σ) r x⟩
  rw [twistedGroupAlgebraInvariants_eq_fixedPoints]
  -- Noether's finiteness theorem for the invariants of a finite group (Artin--Tate).
  exact TauCeti.FixedPoints.finiteType_subalgebra k _ (L ≃ₐ[k] L)

variable [FiniteDimensional k L] [IsGalois k L]

/-- Over a finite Galois extension, scalar extension of the inclusion of the twisted invariants
is injective. -/
theorem liftEquiv_twistedGroupAlgebraInvariants_injective
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) (diagonalizablePointsAction rho)) :
    Function.Injective
      (AlgHom.liftEquiv k L (twistedGroupAlgebraInvariants c)
        (MonoidAlgebra L (Multiplicative M)) (twistedGroupAlgebraInvariants c).val) := by
  have h := liftBaseChange_injective_of_invariant (L := L) (ρ := twistedGroupAlgebraRep c)
    (f := (twistedGroupAlgebraInvariants c).val.toLinearMap) Subtype.val_injective
    (fun σ a x ↦ by simp [twistedGroupAlgebraRep_apply, x.property σ])
  rwa [← AlgHom.liftEquiv_toLinearMap] at h

/-- Over a finite Galois extension, the scalar extension of the twisted invariants to `L` is
`L[Multiplicative M]`. -/
noncomputable def twistedGroupAlgebraInvariantsBaseChangeEquiv
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) (diagonalizablePointsAction rho)) :
    L ⊗[k] twistedGroupAlgebraInvariants c ≃ₐ[L] MonoidAlgebra L (Multiplicative M) :=
  AlgEquiv.ofBijective
    (AlgHom.liftEquiv k L (twistedGroupAlgebraInvariants c)
      (MonoidAlgebra L (Multiplicative M)) (twistedGroupAlgebraInvariants c).val)
    ⟨liftEquiv_twistedGroupAlgebraInvariants_injective c,
      liftEquiv_twistedGroupAlgebraInvariants_surjective c⟩

/-- The equivalence sends `a ⊗ x` to `a • x`. -/
@[simp]
theorem twistedGroupAlgebraInvariantsBaseChangeEquiv_tmul
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) (diagonalizablePointsAction rho)) (a : L)
    (x : twistedGroupAlgebraInvariants c) :
    twistedGroupAlgebraInvariantsBaseChangeEquiv c (a ⊗ₜ[k] x) =
      a • (x : MonoidAlgebra L (Multiplicative M)) :=
  (AlgEquiv.ofBijective_apply _ _ _).trans (AlgHom.liftEquiv_tmul _ a x)

/-- The inverse equivalence sends a twisted invariant `x` to `1 ⊗ x`. -/
@[simp]
theorem twistedGroupAlgebraInvariantsBaseChangeEquiv_symm_apply
    (c : CrossedCocycle (H := Multiplicative M →* Lˣ) (diagonalizablePointsAction rho))
    (x : twistedGroupAlgebraInvariants c) :
    (twistedGroupAlgebraInvariantsBaseChangeEquiv c).symm
      x.val = 1 ⊗ₜ[k] x := by
  apply (twistedGroupAlgebraInvariantsBaseChangeEquiv c).injective
  simp

end TauCeti.GaloisDescent
