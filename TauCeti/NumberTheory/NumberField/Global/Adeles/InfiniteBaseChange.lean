/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Places.Semilocal
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Extension
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Base change of infinite adeles

For a finite extension of number fields `L/K`, scalar extension identifies
`K∞ ⊗[K] L` with `L∞`. The comparison is an algebra equivalence over `K∞` and a
homeomorphism when the tensor product carries the module topology over `K∞`.
Its component at a place of `L` is the semilocal comparison at the place below it.

The construction assembles `infiniteSemilocalEquiv` through Mathlib's
`TensorProduct.piLeft`. This includes the real-to-complex factors of local degree two.
In a tower `K ⊆ L ⊆ M`, the comparison for `M/K` factors through the one for `L/K`
(`infiniteAdeleBaseChangeEquiv_tower`).

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter II, Proposition (8.3).
-/

public section
noncomputable section

open NumberField NumberField.InfinitePlace
open scoped TensorProduct InfiniteAdeleExtension
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace TauCeti.GlobalNumberFields

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

-- The diagonal `K`-action on the infinite adeles of `L` is the composite through `L`.
private local instance (priority := 50) : Algebra K (InfiniteAdeleRing L) :=
  inferInstanceAs (Algebra K ((w : InfinitePlace L) → w.Completion))

private local instance (priority := 50) : IsScalarTower K L (InfiniteAdeleRing L) :=
  inferInstanceAs (IsScalarTower K L ((w : InfinitePlace L) → w.Completion))

private local instance (priority := 50) :
    IsScalarTower K (InfiniteAdeleRing K) (InfiniteAdeleRing L) :=
  IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [algebraMap_infiniteAdeleExtensionAlgebra]
    rw [IsScalarTower.algebraMap_apply K L (InfiniteAdeleRing L)]
    exact (infiniteAdeleExtension_algebraMap K L x).symm

/-- The scalar-extension map of infinite adeles, using the completion maps at the places above
each base place. -/
def infiniteAdeleBaseChangeHom :
    InfiniteAdeleRing K ⊗[K] L →ₐ[InfiniteAdeleRing K] InfiniteAdeleRing L :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _)
    (IsScalarTower.toAlgHom K L (InfiniteAdeleRing L)) fun _ _ ↦ .all _ _

/-- On pure tensors, the base-change map multiplies the extended adele by the diagonal field
element. -/
@[simp]
theorem infiniteAdeleBaseChangeHom_tmul (a : InfiniteAdeleRing K) (x : L) :
    infiniteAdeleBaseChangeHom K L (a ⊗ₜ x) =
      infiniteAdeleExtension K L a * algebraMap L (InfiniteAdeleRing L) x := by
  simp [infiniteAdeleBaseChangeHom, Algebra.ofId_apply,
    algebraMap_infiniteAdeleExtensionAlgebra]

/-- At a place of `L`, a pure tensor is evaluated using the completion map from the place
below it and the local embedding of the field element. -/
@[simp]
theorem infiniteAdeleBaseChangeHom_tmul_apply (a : InfiniteAdeleRing K) (x : L)
    (w : InfinitePlace L) :
    infiniteAdeleBaseChangeHom K L (a ⊗ₜ x) w =
      AbsoluteValue.Completion.map _ w.val (a (w.comap (algebraMap K L))) *
        algebraMap L w.Completion x := by
  rw [infiniteAdeleBaseChangeHom_tmul]
  -- Evaluate multiplication in the infinite-adele type synonym before rewriting its factors.
  change (infiniteAdeleExtension K L a) w *
    (algebraMap L (InfiniteAdeleRing L) x) w = _
  rw [infiniteAdeleExtension_apply, InfiniteAdeleRing.algebraMap_apply]
  rw [NumberField.InfinitePlace.Completion.algebraMap_apply_eq_coe]

/-- **Infinite adeles grouped by places of the base field.** The infinite adeles of `L` are the
product over the infinite places `v` of `K` of the families of components at the places of `L`
above `v`. -/
def infiniteAdelePiLiesOverEquiv :
    InfiniteAdeleRing L ≃+*
      ((v : InfinitePlace K) → (w : {w : InfinitePlace L // w.LiesOver v}) → w.val.Completion) where
  toFun a _ w := a w.val
  invFun a w := a (w.comap (algebraMap K L)) ⟨w, inferInstance⟩
  left_inv _ := rfl
  right_inv a := by
    funext v ⟨w, hw⟩
    have := hw
    have h := InfinitePlace.LiesOver.comap_eq w v
    subst v
    rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

variable {K L} in
/-- The family at `v` of a grouped infinite adele consists of its components above `v`. -/
@[simp]
theorem infiniteAdelePiLiesOverEquiv_apply (a : InfiniteAdeleRing L) (v : InfinitePlace K)
    (w : {w : InfinitePlace L // w.LiesOver v}) :
    infiniteAdelePiLiesOverEquiv K L a v w = a w.val :=
  (rfl)

variable {K L} in
/-- Ungrouping reads the component at a place `w` of `L` off the family at the place below `w`. -/
@[simp]
theorem infiniteAdelePiLiesOverEquiv_symm_apply
    (a : (v : InfinitePlace K) → (w : {w : InfinitePlace L // w.LiesOver v}) → w.val.Completion)
    (w : InfinitePlace L) :
    (infiniteAdelePiLiesOverEquiv K L).symm a w =
      a (w.comap (algebraMap K L)) ⟨w, inferInstance⟩ :=
  (rfl)

section

variable [NumberField L]

open scoped Classical in
private def baseChangeLinearEquiv [NumberField K] :
    InfiniteAdeleRing K ⊗[K] L ≃ₗ[K] InfiniteAdeleRing L :=
  (TensorProduct.piLeft K L (fun v : InfinitePlace K ↦ v.Completion)).trans
    ((LinearEquiv.piCongrRight fun v ↦
      (infiniteSemilocalEquiv L v).toLinearEquiv.restrictScalars K).trans
        ((infiniteAdelePiLiesOverEquiv K L).toAddEquiv.toLinearEquiv fun _ _ ↦ rfl).symm)

private theorem baseChangeLinearEquiv_apply [NumberField K] (t : InfiniteAdeleRing K ⊗[K] L) :
    baseChangeLinearEquiv K L t = infiniteAdeleBaseChangeHom K L t := by
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    funext w
    rw [infiniteAdeleBaseChangeHom_tmul]
    -- The finite-product tensor equivalence and regrouping are implementation maps;
    -- reduce their component projections before applying the public semilocal formula.
    change infiniteSemilocalEquiv L (w.comap (algebraMap K L))
      (a (w.comap (algebraMap K L)) ⊗ₜ x) ⟨w, inferInstance⟩ = _
    rw [infiniteSemilocalEquiv_tmul]
    -- Product evaluation in the infinite-adele type synonym does not rewrite by `Pi.mul_apply`.
    change _ = (infiniteAdeleExtension K L a) w *
      (algebraMap L (InfiniteAdeleRing L) x) w
    rw [infiniteAdeleExtension_apply, InfiniteAdeleRing.algebraMap_apply]
    rw [NumberField.InfinitePlace.Completion.algebraMap_apply_eq_coe,
      AbsoluteValue.Completion.algebraMap_apply_of_liesOver]
  | add t u ht hu => simp [ht, hu]

/-- The archimedean semilocal decompositions assemble to a bijective base-change map. -/
theorem infiniteAdeleBaseChangeHom_bijective :
    Function.Bijective (infiniteAdeleBaseChangeHom K L) := by
  -- `K` embeds in the number field `L`, so it is a number field
  have : CharZero K := (algebraMap K L).charZero
  have : FiniteDimensional ℚ K :=
    Module.Finite.of_injective (algebraMap K L).toRatAlgHom.toLinearMap
      (algebraMap K L).injective
  have : NumberField K := ⟨⟩
  have h : ⇑(baseChangeLinearEquiv K L) = ⇑(infiniteAdeleBaseChangeHom K L) :=
    funext (baseChangeLinearEquiv_apply K L)
  rw [← h]
  exact (baseChangeLinearEquiv K L).bijective

/-- Base change of infinite adeles is an algebra equivalence over the infinite adele ring of
the base field, independently of a topology on the tensor product. -/
def infiniteAdeleBaseChangeAlgEquiv :
    InfiniteAdeleRing K ⊗[K] L ≃ₐ[InfiniteAdeleRing K] InfiniteAdeleRing L :=
  AlgEquiv.ofBijective (infiniteAdeleBaseChangeHom K L)
    (infiniteAdeleBaseChangeHom_bijective K L)

/-- Forgetting invertibility recovers the canonical base-change homomorphism. -/
@[simp]
theorem infiniteAdeleBaseChangeAlgEquiv_toAlgHom :
    (infiniteAdeleBaseChangeAlgEquiv K L).toAlgHom = infiniteAdeleBaseChangeHom K L :=
  (rfl)

/-- As a function, the algebraic comparison is the canonical base-change homomorphism. -/
theorem coe_infiniteAdeleBaseChangeAlgEquiv :
    ⇑(infiniteAdeleBaseChangeAlgEquiv K L) = infiniteAdeleBaseChangeHom K L :=
  (rfl)

/-- The algebraic comparison sends a pure tensor to the extended adele times the diagonal
field element. -/
@[simp]
theorem infiniteAdeleBaseChangeAlgEquiv_tmul (a : InfiniteAdeleRing K) (x : L) :
    infiniteAdeleBaseChangeAlgEquiv K L (a ⊗ₜ x) =
      infiniteAdeleExtension K L a * algebraMap L (InfiniteAdeleRing L) x :=
  infiniteAdeleBaseChangeHom_tmul K L a x

/-- The algebraic inverse comparison sends a diagonal field element to `1 ⊗ x`. -/
@[simp]
theorem infiniteAdeleBaseChangeAlgEquiv_symm_algebraMap (x : L) :
    (infiniteAdeleBaseChangeAlgEquiv K L).symm
      (algebraMap L (InfiniteAdeleRing L) x) = 1 ⊗ₜ[K] x := by
  apply (infiniteAdeleBaseChangeAlgEquiv K L).injective
  simp

/-- The algebraic comparison sends `1 ⊗ x` to the diagonal field element. -/
theorem infiniteAdeleBaseChangeAlgEquiv_one_tmul (x : L) :
    infiniteAdeleBaseChangeAlgEquiv K L (1 ⊗ₜ[K] x) = algebraMap L (InfiniteAdeleRing L) x := by
  simp

end

variable [NumberField K] [NumberField L] [TopologicalSpace (InfiniteAdeleRing K ⊗[K] L)]
  [IsModuleTopology (InfiniteAdeleRing K) (InfiniteAdeleRing K ⊗[K] L)]

/-- Base change of infinite adeles is a continuous algebra equivalence over the infinite adele
ring of the base field. The source carries its module topology over that ring. -/
def infiniteAdeleBaseChangeEquiv :
    InfiniteAdeleRing K ⊗[K] L ≃A[InfiniteAdeleRing K] InfiniteAdeleRing L := by
  let e := infiniteAdeleBaseChangeAlgEquiv K L
  letI : ContinuousSMul (InfiniteAdeleRing K) (InfiniteAdeleRing L) :=
    continuousSMul_of_algebraMap _ _ (by
      rw [algebraMap_infiniteAdeleExtensionAlgebra]
      exact continuous_infiniteAdeleExtension K L)
  have hc : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  -- A finite scalar-extended basis presents the tensor product as a finite product of
  -- sigma-compact infinite adele rings. The additive open mapping theorem then gives the inverse.
  letI := IsModuleTopology.isTopologicalAddGroup (InfiniteAdeleRing K)
    (InfiniteAdeleRing K ⊗[K] L)
  let b := (Module.finBasis K L).baseChange (InfiniteAdeleRing K)
  have hs := isSigmaCompact_range
    (IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap)
  have hb : Function.Surjective b.equivFun.symm.toLinearMap := b.equivFun.symm.surjective
  rw [hb.range_eq] at hs
  letI : SigmaCompactSpace (InfiniteAdeleRing K ⊗[K] L) := isSigmaCompact_univ_iff.mp hs
  have ho : IsOpenMap e := e.toAddMonoidHom.isOpenMap_of_sigmaCompact e.surjective hc
  exact
    { toAlgEquiv := e
      continuous_toFun := hc
      continuous_invFun := (e.toEquiv.toHomeomorphOfContinuousOpen hc ho).symm.continuous }

/-- Forgetting continuity recovers the algebraic base-change equivalence. -/
@[simp]
theorem infiniteAdeleBaseChangeEquiv_toAlgEquiv :
    (infiniteAdeleBaseChangeEquiv K L).toAlgEquiv = infiniteAdeleBaseChangeAlgEquiv K L :=
  (rfl)

/-- The continuous comparison sends a pure tensor to the extended adele times the diagonal
field element. -/
@[simp]
theorem infiniteAdeleBaseChangeEquiv_tmul (a : InfiniteAdeleRing K) (x : L) :
    infiniteAdeleBaseChangeEquiv K L (a ⊗ₜ x) =
      infiniteAdeleExtension K L a * algebraMap L (InfiniteAdeleRing L) x :=
  infiniteAdeleBaseChangeAlgEquiv_tmul K L a x

/-- The continuous comparison sends `1 ⊗ x` to the diagonal field element. -/
theorem infiniteAdeleBaseChangeEquiv_one_tmul (x : L) :
    infiniteAdeleBaseChangeEquiv K L (1 ⊗ₜ[K] x) = algebraMap L (InfiniteAdeleRing L) x := by
  simp

/-- At a place of `L`, the continuous comparison evaluates a pure tensor using the completion
map from the place below it and the local embedding of the field element. -/
@[simp]
theorem infiniteAdeleBaseChangeEquiv_tmul_apply (a : InfiniteAdeleRing K) (x : L)
    (w : InfinitePlace L) :
    infiniteAdeleBaseChangeEquiv K L (a ⊗ₜ x) w =
      AbsoluteValue.Completion.map _ w.val (a (w.comap (algebraMap K L))) *
        algebraMap L w.Completion x := by
  have h : (infiniteAdeleBaseChangeEquiv K L).toAlgHom =
      infiniteAdeleBaseChangeHom K L := by simp
  exact (congrArg (fun b : InfiniteAdeleRing L ↦ b w)
    (AlgHom.congr_fun h (a ⊗ₜ[K] x))).trans
      (infiniteAdeleBaseChangeHom_tmul_apply K L a x w)

/-- The inverse comparison sends a diagonal field element to `1 ⊗ x`. -/
@[simp]
theorem infiniteAdeleBaseChangeEquiv_symm_algebraMap (x : L) :
    (infiniteAdeleBaseChangeEquiv K L).symm
      (algebraMap L (InfiniteAdeleRing L) x) = 1 ⊗ₜ[K] x := by
  exact infiniteAdeleBaseChangeAlgEquiv_symm_algebraMap K L x

/-- **Base change of infinite adeles in a tower** `K ⊆ L ⊆ M`: the comparison for `M/K` factors
through the comparison for `L/K`, followed by the comparison for `M/L`. -/
theorem infiniteAdeleBaseChangeEquiv_tower (M : Type*) [Field M] [NumberField M] [Algebra K M]
    [Algebra L M] [IsScalarTower K L M] [TopologicalSpace (InfiniteAdeleRing K ⊗[K] M)]
    [IsModuleTopology (InfiniteAdeleRing K) (InfiniteAdeleRing K ⊗[K] M)]
    [TopologicalSpace (InfiniteAdeleRing L ⊗[L] M)]
    [IsModuleTopology (InfiniteAdeleRing L) (InfiniteAdeleRing L ⊗[L] M)]
    (a : InfiniteAdeleRing K) (z : M) :
    infiniteAdeleBaseChangeEquiv K M (a ⊗ₜ z) =
      infiniteAdeleBaseChangeEquiv L M (infiniteAdeleBaseChangeEquiv K L (a ⊗ₜ 1) ⊗ₜ z) := by
  simp only [infiniteAdeleBaseChangeEquiv_tmul, map_one, mul_one]
  rw [← infiniteAdeleExtension_comp K L M, RingHom.comp_apply]

/-- Evaluating `infiniteAdeleBaseChangeEquiv K L s` at a place `w ∣ v` of `L` agrees with
applying the archimedean semilocal comparison at `v` to the `v`-component tensor of `s`. -/
theorem infiniteAdeleBaseChangeEquiv_apply_of_liesOver (v : InfinitePlace K)
    [TopologicalSpace (v.Completion ⊗[K] L)]
    [IsModuleTopology v.Completion (v.Completion ⊗[K] L)]
    (s : InfiniteAdeleRing K ⊗[K] L) (w : {w : InfinitePlace L // w.LiesOver v}) :
    infiniteAdeleBaseChangeEquiv K L s w.val =
      infiniteSemilocalContinuousEquiv L v
        (Algebra.TensorProduct.rTensor L
          (Pi.evalAlgHom K (fun v' : InfinitePlace K ↦ v'.Completion) v) s) w := by
  induction s using TensorProduct.inductionOn with
  | tmul a x =>
    obtain ⟨w, hw⟩ := w
    obtain rfl : w.comap (algebraMap K L) = v := InfinitePlace.LiesOver.comap_eq w v
    simp [AbsoluteValue.Completion.algebraMap_apply_of_liesOver]
  | add s₁ s₂ hs₁ hs₂ =>
    simp only [map_add, Pi.add_apply]
    exact congrArg₂ (· + ·) hs₁ hs₂

/-- Pure-tensor form of `infiniteAdeleBaseChangeEquiv_apply_of_liesOver`. -/
theorem infiniteAdeleBaseChangeEquiv_tmul_apply_of_liesOver (v : InfinitePlace K)
    [TopologicalSpace (v.Completion ⊗[K] L)]
    [IsModuleTopology v.Completion (v.Completion ⊗[K] L)]
    (a : InfiniteAdeleRing K) (x : L) (w : {w : InfinitePlace L // w.LiesOver v}) :
    infiniteAdeleBaseChangeEquiv K L (a ⊗ₜ[K] x) w.val =
      infiniteSemilocalContinuousEquiv L v (a v ⊗ₜ[K] x) w := by
  simpa only [Algebra.TensorProduct.rTensor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Pi.evalAlgHom_apply] using infiniteAdeleBaseChangeEquiv_apply_of_liesOver K L v (a ⊗ₜ[K] x) w

end TauCeti.GlobalNumberFields
