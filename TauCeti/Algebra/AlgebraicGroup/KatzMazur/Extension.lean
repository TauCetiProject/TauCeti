/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.KatzMazur.Basic
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.AdjoinRoot
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# The Katz–Mazur group scheme as an extension of `ℤ/n` by `μ_n`

Let `R` be a commutative ring, `n` a nonzero natural number and `ε` a unit of `R`. The Katz–Mazur
group scheme `T_ε = ⨿_{0 ≤ i < n} Spec R[X] / (X ^ n - ε ^ i)` sits in a short exact sequence

```text
  0 → μ_n → T_ε → ℤ/n → 0,
```

where `T_ε → ℤ/n` takes the component of index `i` to `i`, and `μ_n → T_ε` is the inclusion of the
component `Spec R[X] / (X ^ n - 1)` of index `0`. This file constructs the two homomorphisms on
coordinate rings, computes them on points, and proves that the sequence is exact.

The map `T_ε → ℤ/n` is faithfully flat because the powers `1, X, …, X ^ (n - 1)` form a basis of
the coordinate ring of `T_ε` over that of `ℤ/n`.

## Main declarations

* `TauCeti.KatzMazurGroup.projection n ε`: the coordinate homomorphism of `T_ε → ℤ/n`.
* `TauCeti.KatzMazurGroup.inclusion n ε`: the coordinate homomorphism of `μ_n → T_ε`.
* `TauCeti.KatzMazurGroup.componentZeroEquiv n ε`: the component of `T_ε` of index `0` is `μ_n`. The
  map `μ_n → T_ε` is its inclusion (`TauCeti.KatzMazurGroup.inclusion_apply_eq_componentZeroEquiv`).
* `TauCeti.KatzMazurGroup.isShortExact`: the sequence `0 → μ_n → T_ε → ℤ/n → 0` is exact.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Interlude 8.7.
* R. Schoof, *Abelian varieties over cyclotomic fields with good reduction everywhere*,
  Math. Ann. 325 (2003), §2.
-/

public section

open Polynomial WithConv Algebra.TensorProduct Bialgebra
open scoped TensorProduct

namespace TauCeti.KatzMazurGroup

universe u

noncomputable section

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] {ε : Rˣ}
variable {A : Type*} [CommRing A] [Algebra R A]

section Projection

variable (n ε) in
/-- The algebra homomorphism underlying `projection`. -/
private def projectionAlgHom :
    ConstantGroup.coordinateRing R (Multiplicative (ZMod n)) →ₐ[R] coordinateRing n ε :=
  (equivPi n ε).symm.toAlgHom.comp <| AlgHom.pi fun i ↦
    (Algebra.ofId R _).comp (ConstantGroup.eval R _ (.ofAdd i))

private theorem component_comp_projectionAlgHom (i : ZMod n) :
    (component n ε i).comp (projectionAlgHom n ε) =
      (Algebra.ofId R _).comp (ConstantGroup.eval R _ (.ofAdd i)) :=
  AlgHom.ext fun _ ↦ component_equivPi_symm n ε _ i

private theorem point_comp_projectionAlgHom (x : pairSubgroup n ε A) :
    (point x).comp (projectionAlgHom n ε) =
      (Algebra.ofId R A).comp (ConstantGroup.eval R _ (.ofAdd (x.val.1.toAdd : ZMod n))) := by
  induction x using pairSubgroup_induction with
  | mul_shift_zpow x k h => rw [point_mul_shift_zpow, h]; simp
  | pairMap_rootPair i g =>
    rw [← comp_point, point_rootPair, AlgHom.comp_assoc, component_comp_projectionAlgHom,
      ← AlgHom.comp_assoc]
    congr 1
    · exact Subsingleton.elim _ _
    · simp

variable (n ε) in
/-- The bialgebra homomorphism from the coordinate ring of the constant group `ℤ/n` to that of
`T_ε` which corresponds to the homomorphism `T_ε → ℤ/n`, `(i, s) ↦ i`. -/
def projection :
    ConstantGroup.coordinateRing R (Multiplicative (ZMod n)) →ₐc[R] coordinateRing n ε :=
  bialgHomOfPoint (projectionAlgHom n ε)
    (by
      rw [point_comp_projectionAlgHom, ← ConstantGroup.eval_one_eq_counitAlgHom]
      ext
      simp)
    fun {A} _ _ x y ↦ by
      have h := ConstantGroup.ofConv_mul_ofId_comp_eval (R := R) (A := A)
        (Multiplicative.ofAdd (x.val.1.toAdd : ZMod n)) (.ofAdd (y.val.1.toAdd : ZMod n))
      rw [AlgHom.convMul_def, ofConv_toConv, ← AlgHom.comp_assoc, ← productMap_eq_comp_map] at h
      simp only [point_comp_projectionAlgHom]
      refine h.trans ?_
      simp

private theorem projection_apply (f : ConstantGroup.coordinateRing R (Multiplicative (ZMod n))) :
    projection n ε f = projectionAlgHom n ε f :=
  DFunLike.congr_fun (toAlgHom_bialgHomOfPoint _ _ _) f

/-- On the component over `i : ℤ/n`, the homomorphism `T_ε → ℤ/n` is constant with value `i`. -/
@[simp]
theorem component_projection (i : ZMod n)
    (f : ConstantGroup.coordinateRing R (Multiplicative (ZMod n))) :
    component n ε i (projection n ε f) =
      algebraMap R _ (ConstantGroup.functionAlgEquiv R _ f (.ofAdd i)) := by
  rw [projection_apply, ← AlgHom.comp_apply, component_comp_projectionAlgHom, AlgHom.comp_apply,
    ConstantGroup.eval_apply, Algebra.ofId_apply]

/-- The homomorphism `T_ε → ℤ/n` takes the point given by a pair `(m, s)` to the class of `m`. -/
@[simp]
theorem point_projection (x : pairSubgroup n ε A)
    (f : ConstantGroup.coordinateRing R (Multiplicative (ZMod n))) :
    point x (projection n ε f) = algebraMap R A
      (ConstantGroup.functionAlgEquiv R _ f (.ofAdd (x.val.1.toAdd : ZMod n))) := by
  rw [projection_apply, ← AlgHom.comp_apply, point_comp_projectionAlgHom, AlgHom.comp_apply,
    ConstantGroup.eval_apply, Algebra.ofId_apply]

end Projection

section Inclusion

open RootsOfUnityGroup

variable (n ε) in
/-- The pair `(0, g)` for the generator `g` of the group algebra of `ℤ/n`, which is the coordinate
ring of `μ_n`. -/
def generatorPair : pairSubgroup n ε (MonoidAlgebra R (Multiplicative (ZMod n))) :=
  ⟨(1, .ofPowEqOne _ n (single_generator_pow_eq_one n) (NeZero.ne n)), by simp⟩

@[simp]
theorem fst_generatorPair : (generatorPair n ε).val.1 = 1 := (rfl)

@[simp]
theorem val_snd_generatorPair :
    ((generatorPair n ε).val.2 : MonoidAlgebra R (Multiplicative (ZMod n))) =
      MonoidAlgebra.single (generator n) 1 := (rfl)

variable (n ε) in
/-- The bialgebra homomorphism from the coordinate ring of `T_ε` to the coordinate ring
`R[ℤ/n]` of `μ_n` which corresponds to the homomorphism `μ_n → T_ε`, `s ↦ (0, s)`. -/
def inclusion : coordinateRing n ε →ₐc[R] MonoidAlgebra R (Multiplicative (ZMod n)) :=
  .ofAlgHom (point (generatorPair n ε))
    (by
      rw [counitAlgHom_eq, counit_eq_point_one, comp_point]
      congr 1
      ext <;> simp)
    (by
      have h : map (point (generatorPair n ε)) (point (generatorPair n ε)) =
          productMap (point (pairMap n ε includeLeft (generatorPair n ε)))
            (point (pairMap n ε includeRight (generatorPair n ε))) := by
        rw [← comp_point, ← comp_point]
        ext <;> simp
      rw [h, comulAlgHom_eq, productMap_point_comp_comul, comp_point]
      congr 1
      ext <;> simp)

/-- The homomorphism `μ_n → T_ε` is the point of `T_ε` given by the pair `(0, g)`. -/
theorem inclusion_apply (x : coordinateRing n ε) :
    inclusion n ε x = point (generatorPair n ε) x :=
  (rfl)

@[simp]
theorem inclusion_root :
    inclusion n ε (root n ε) = MonoidAlgebra.single (generator n) 1 :=
  (point_root (generatorPair n ε)).trans <| by simp

variable (n ε) in
/-- The component of index `0` of `T_ε` is `μ_n`: the isomorphism of coordinate rings
`R[X] / (X ^ n - ε ^ 0) ≃ R[ℤ/n]` taking the class of `X` to the standard generator. -/
def componentZeroEquiv :
    AdjoinRoot (relation n ε 0) ≃ₐ[R] MonoidAlgebra R (Multiplicative (ZMod n)) :=
  (AdjoinRoot.algEquivOfEq R _ _ (by simp [ZMod.val_zero])).trans (adjoinRootEquiv n)

@[simp]
theorem componentZeroEquiv_root :
    componentZeroEquiv n ε (AdjoinRoot.root _) = MonoidAlgebra.single (generator n) 1 := by
  simp [componentZeroEquiv, AdjoinRoot.algEquivOfEq_root]

@[simp]
theorem componentZeroEquiv_symm_single_generator :
    (componentZeroEquiv n ε).symm (MonoidAlgebra.single (generator n) 1) = AdjoinRoot.root _ := by
  rw [AlgEquiv.symm_apply_eq, componentZeroEquiv_root]

/-- The homomorphism `μ_n → T_ε` is the inclusion of the component of index `0`, which is identified
with `μ_n` by `componentZeroEquiv`. -/
theorem inclusion_apply_eq_componentZeroEquiv (x : coordinateRing n ε) :
    inclusion n ε x = componentZeroEquiv n ε (component n ε 0 x) := by
  have h : generatorPair n ε =
      pairMap n ε (componentZeroEquiv n ε : _ →ₐ[R] _) (rootPair ε 0) := by
    ext <;> simp
  have h' : point (generatorPair n ε) =
      (componentZeroEquiv n ε : _ →ₐ[R] _).comp (component n ε 0) := by
    rw [h, ← comp_point, point_rootPair]
  exact DFunLike.congr_fun h' x

end Inclusion

section Exact

/-- The composite `μ_n → T_ε → ℤ/n` is trivial. -/
@[simp]
theorem inclusion_projection (f : ConstantGroup.coordinateRing R (Multiplicative (ZMod n))) :
    inclusion n ε (projection n ε f) = algebraMap R _ (Coalgebra.counit (R := R) f) := by
  rw [inclusion_apply_eq_componentZeroEquiv, component_projection, AlgEquiv.commutes, ofAdd_zero,
    ConstantGroup.counit_apply]

/-- The homomorphism `T_ε → ℤ/n` is faithfully flat. -/
theorem faithfullyFlat_projection :
    (projection n ε).toAlgHom.toRingHom.FaithfullyFlat := by
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R (coordinateRing n ε)
    have := Module.subsingleton R (ConstantGroup.coordinateRing R (Multiplicative (ZMod n)))
    exact .of_bijective ⟨Function.injective_of_subsingleton _,
      Function.surjective_to_subsingleton _⟩
  -- The products of the powers `X ^ k`, for `0 ≤ k < n`, with the indicator functions of the
  -- components form a basis of the coordinate ring of `T_ε`.
  let β : Module.Basis (Multiplicative (ZMod n) × Fin n) R (coordinateRing n ε) :=
    ((Pi.basis fun i : ZMod n ↦ ((AdjoinRoot.powerBasis' (monic_relation n ε i)).basis.reindex
      (finCongr (natDegree_X_pow_sub_C (a := ((ε ^ i.val : Rˣ) : R)))))).map
        (equivPi n ε).symm.toLinearEquiv).reindex
      ((Equiv.sigmaEquivProd _ _).trans (Multiplicative.ofAdd.prodCongr (.refl _)))
  refine RingHom.FaithfullyFlat.of_basis_mul _
    ((Pi.basisFun R _).map (ConstantGroup.functionAlgEquiv R _).symm.toLinearEquiv)
    (fun k : Fin n ↦ root n ε ^ (k : ℕ)) β fun i k ↦ ?_
  obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective i
  ext j
  obtain rfl | h := eq_or_ne j i
  · simp [β, finCongr, -ConstantGroup.functionAlgEquiv_apply]
  · simp [β, -ConstantGroup.functionAlgEquiv_apply, h]

/-- The homomorphism `μ_n → T_ε` is a closed immersion. -/
theorem inclusion_surjective : Function.Surjective (inclusion n ε) := by
  have h : ⇑(inclusion n ε) = componentZeroEquiv n ε ∘ component n ε 0 :=
    funext inclusion_apply_eq_componentZeroEquiv
  exact h ▸ (componentZeroEquiv n ε).surjective.comp (component_surjective n ε 0)

/-- **The Katz–Mazur extension.** The sequence `0 → μ_n → T_ε → ℤ/n → 0` is exact. -/
theorem isShortExact :
    CommHopfAlgCat.IsShortExact
      (Q := .of R (ConstantGroup.coordinateRing R (Multiplicative (ZMod n))))
      (G := .of R (coordinateRing n ε))
      (N := .of R (MonoidAlgebra R (Multiplicative (ZMod n))))
      (_root_.CommHopfAlgCat.ofHom (projection n ε))
      (_root_.CommHopfAlgCat.ofHom (inclusion n ε)) where
  faithfullyFlat := faithfullyFlat_projection
  surjective := inclusion_surjective
  ker_eq := by
    refine le_antisymm (fun x hx ↦ ?_) ?_
    · -- An element vanishing on the component of index `0` is a multiple of the image of the
      -- function `1 - δ₀` on `ℤ/n`.
      have hx : component n ε 0 x = 0 := by
        have hx : inclusion n ε x = 0 := hx
        rwa [inclusion_apply_eq_componentZeroEquiv,
          map_eq_zero_iff _ (componentZeroEquiv n ε).injective] at hx
      classical
      have h : x = x * projection n ε (1 - ConstantGroup.delta R _ 1) := by
        ext i
        by_cases hi : i = 0
        · subst hi
          simp [hx]
        · simp [-ConstantGroup.functionAlgEquiv_apply, hi]
      rw [h]
      refine Ideal.mul_mem_left _ x (CommHopfAlgCat.mem_kernelHopfIdeal_of_mem_augmentation
        (H := .of R (ConstantGroup.coordinateRing R (Multiplicative (ZMod n))))
        (K := .of R (coordinateRing n ε)) (_root_.CommHopfAlgCat.ofHom (projection n ε)) ?_)
      simp [-ConstantGroup.functionAlgEquiv_apply]
    · refine (CommHopfAlgCat.comp_eq_unit_comp_counit_iff _ _).1 ?_
      exact _root_.CommHopfAlgCat.hom_ext (BialgHom.ext inclusion_projection)

end Exact

end

end TauCeti.KatzMazurGroup
