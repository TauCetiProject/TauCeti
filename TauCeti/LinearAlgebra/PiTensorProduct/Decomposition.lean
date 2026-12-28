/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.Slot.Sum
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.GroupTheory.GroupAction.Orbit.PrimeOrder
public import Mathlib.LinearAlgebra.PiTensorProduct.DirectSum
import Mathlib.GroupTheory.GroupAction.SubMulAction
import TauCeti.Algebra.DirectSum.Sigma
import TauCeti.Algebra.Group.Action.End

/-!
# The total-degree decomposition of a finite tensor product

If each factor is the internal direct sum of its homogeneous pieces, the total-degree pieces
of their finite tensor product also form an internal direct sum. This equips the existing
`TauCeti.PiTensorProduct.totalDegreePiece` with `DirectSum.Decomposition`, so that every tensor
has a unique finite homogeneous expansion. The equivalence `totalDegreePieceEquiv` further splits
each degree into multidegrees, and `multidegreePiece` is the part of one multidegree. In particular
the construction applies to tensor products of total resolutions, where a comparison map is
assembled degree by degree.

A group acting on the index type permutes the multidegrees of a given total degree
(`multidegreeAction`), as it permutes the factors of a tensor power of a graded module.

The construction distributes the tensor product over the direct sums using Mathlib's
`PiTensorProduct.ofDirectSumEquiv`, then collects multidegrees with the same sum. It needs no
flatness hypothesis: the inclusions of the homogeneous pieces are split. For an empty family,
the empty tensor product is concentrated in degree zero; the same construction covers this case.
-/

public section

open scoped TensorProduct
open DirectSum

namespace TauCeti.PiTensorProduct

universe u v w z

variable {R : Type u} [CommSemiring R] {ι : Type v} [Fintype ι]
  {A : Type w} [AddCommMonoid A] [DecidableEq A]
  {M : ι → Type z} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  (ℳ : ∀ i, A → Submodule R (M i)) [hℳ : ∀ i, DirectSum.Decomposition (ℳ i)]

open _root_.PiTensorProduct

private abbrev degreeLayer (n : A) :=
  ⨁ p : {p : ι → A // ∑ i, p i = n}, ⨂[R] i, ℳ i (p.val i)

-- Expand every factor, then collect the resulting tuples by their sum.
private noncomputable def totalDegreeEquiv :
    (⨂[R] i, M i) ≃ₗ[R] ⨁ n, degreeLayer ℳ n :=
  let e : (⨂[R] i, M i) ≃ₗ[R] ⨁ p : ι → A, ⨂[R] i, ℳ i (p i) :=
    (congr fun i ↦ decomposeLinearEquiv (ℳ i)).trans ofDirectSumEquiv
  e.trans (sigmaFiberLinearEquiv R fun p : ι → A ↦ ∑ i, p i)

private theorem totalDegreeEquiv_symm_lof_comp_lof (n : A)
    (p : {p : ι → A // ∑ i, p i = n}) :
    ((totalDegreeEquiv ℳ).symm.toLinearMap ∘ₗ lof R _ _ n) ∘ₗ lof R _ _ p =
      _root_.PiTensorProduct.map (fun i ↦ (ℳ i (p.val i)).subtype) := by
  obtain ⟨p, rfl⟩ := p
  apply _root_.PiTensorProduct.ext
  ext x
  apply (totalDegreeEquiv ℳ).injective
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    map_tprod, Submodule.subtype_apply]
  simp only [totalDegreeEquiv, LinearEquiv.trans_apply, congr_tprod,
    decomposeLinearEquiv_apply_coe, ofDirectSumEquiv_tprod_lof, sigmaFiberLinearEquiv_lof]

private theorem range_totalDegreeEquiv_symm_lof (n : A) :
    LinearMap.range ((totalDegreeEquiv ℳ).symm.toLinearMap ∘ₗ lof R _ _ n) =
      totalDegreePiece ι ℳ n := by
  have htop := (DirectSum.isInternal_summand (R := R)
    (M := fun p : {p : ι → A // ∑ i, p i = n} ↦ ⨂[R] i, ℳ i (p.val i))).submodule_iSup_eq_top
  rw [LinearMap.range_eq_map, ← htop, Submodule.map_iSup, totalDegreePiece_eq_iSup]
  simp only [DirectSum.summand_def, ← LinearMap.range_comp, totalDegreeEquiv_symm_lof_comp_lof,
    iSup_subtype]

/-- The degree-`n` piece is the direct sum of the tensor products of homogeneous pieces
whose degrees sum to `n`. -/
noncomputable def totalDegreePieceEquiv (n : A) :
    totalDegreePiece ι ℳ n ≃ₗ[R]
      ⨁ p : {p : ι → A // ∑ i, p i = n}, ⨂[R] i, ℳ i (p.val i) :=
  ((LinearEquiv.ofInjective ((totalDegreeEquiv ℳ).symm.toLinearMap ∘ₗ lof R _ _ n)
    ((totalDegreeEquiv ℳ).symm.injective.comp (of_injective n))).trans
      (LinearEquiv.ofEq _ _ (range_totalDegreeEquiv_symm_lof ℳ n))).symm

private theorem coe_totalDegreePieceEquiv_symm (n : A) (y : degreeLayer ℳ n) :
    ((totalDegreePieceEquiv ℳ n).symm y : ⨂[R] i, M i) =
      (totalDegreeEquiv ℳ).symm (lof R _ _ n y) := by
  rw [totalDegreePieceEquiv, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]

/-- The total-degree pieces decompose the tensor product whenever the homogeneous pieces
decompose every factor. -/
theorem isInternal_totalDegreePiece :
    DirectSum.IsInternal (totalDegreePiece ι ℳ) :=
  TauCeti.DirectSum.isInternal_of_lof (fun n ↦ (totalDegreePieceEquiv ℳ n).symm)
    (totalDegreeEquiv ℳ).symm fun n y ↦ (coe_totalDegreePieceEquiv_symm ℳ n y).symm

/-- The total-degree decomposition induced by the gradings of the tensor factors. -/
noncomputable instance totalDegreePieceDecomposition :
    DirectSum.Decomposition (totalDegreePiece ι ℳ) :=
  (isInternal_totalDegreePiece ℳ).chooseDecomposition

/-- Reassembling a tensor in one multidegree includes the tensor product of the homogeneous pieces
in the tensor product of the ambient modules. -/
theorem coe_totalDegreePieceEquiv_symm_lof (n : A) (p : {p : ι → A // ∑ i, p i = n})
    (y : ⨂[R] i, ℳ i (p.val i)) :
    ((totalDegreePieceEquiv ℳ n).symm (lof R _ _ p y) : ⨂[R] i, M i) =
      _root_.PiTensorProduct.map (fun i ↦ (ℳ i (p.val i)).subtype) y := by
  rw [coe_totalDegreePieceEquiv_symm]
  exact LinearMap.congr_fun (totalDegreeEquiv_symm_lof_comp_lof ℳ n p) y

/-- Reassembling a pure tensor in one multidegree includes each factor in its ambient module. -/
@[simp]
theorem coe_totalDegreePieceEquiv_symm_lof_tprod (n : A) (p : {p : ι → A // ∑ i, p i = n})
    (x : ∀ i, ℳ i (p.val i)) :
    ((totalDegreePieceEquiv ℳ n).symm (lof R _ _ p (tprod R x)) : ⨂[R] i, M i) =
      ⨂ₜ[R] i, (x i : M i) := by
  rw [coe_totalDegreePieceEquiv_symm_lof, map_tprod]
  simp only [Submodule.subtype_apply]

/-- Each multidegree component is the tensor product of the corresponding projections. -/
theorem totalDegreePieceEquiv_apply (n : A) (x : totalDegreePiece ι ℳ n)
    (p : {p : ι → A // ∑ i, p i = n}) :
    totalDegreePieceEquiv ℳ n x p =
      _root_.PiTensorProduct.map (fun i ↦ homogeneousProj (ℳ i) (p.val i)) x.val := by
  have h : totalDegreePieceEquiv ℳ n x = totalDegreeEquiv ℳ x n := by
    obtain ⟨y, rfl⟩ := (totalDegreePieceEquiv ℳ n).symm.surjective x
    rw [LinearEquiv.apply_symm_apply, coe_totalDegreePieceEquiv_symm,
      LinearEquiv.apply_symm_apply, lof_apply]
  rw [h, totalDegreeEquiv, LinearEquiv.trans_apply, sigmaFiberLinearEquiv_apply_apply]
  generalize x.val = z
  induction z using _root_.PiTensorProduct.induction_on with
  | add a b ha hb => rw [map_add, DirectSum.add_apply, map_add, ha, hb]
  | smul_tprod r y =>
    simp only [map_smul, DirectSum.smul_apply, LinearEquiv.trans_apply, congr_tprod,
      ofDirectSumEquiv_tprod_apply, map_tprod, homogeneousProj_apply, decomposeLinearEquiv_apply]

/-- The part of multidegree `p` of the piece of total degree `n = ∑ i, p i`: the image of the tensor
product of the homogeneous pieces `ℳ i (p i)`, a summand of `totalDegreePieceEquiv`. -/
noncomputable def multidegreePiece (n : A) (p : {p : ι → A // ∑ i, p i = n}) :
    Submodule R (totalDegreePiece ι ℳ n) :=
  (summand R (fun p : {p : ι → A // ∑ i, p i = n} ↦ ⨂[R] i, ℳ i (p.val i)) p).map
    (totalDegreePieceEquiv ℳ n).symm.toLinearMap

/-- The part of multidegree `p` is the image of the `p`-th summand under the inverse of
`totalDegreePieceEquiv`. -/
theorem multidegreePiece_def (n : A) (p : {p : ι → A // ∑ i, p i = n}) :
    multidegreePiece ℳ n p =
      (summand R (fun p : {p : ι → A // ∑ i, p i = n} ↦ ⨂[R] i, ℳ i (p.val i)) p).map
        (totalDegreePieceEquiv ℳ n).symm.toLinearMap :=
  (rfl)

/-- A tensor of total degree `n` has multidegree `p` if it comes from the tensor product of the
homogeneous pieces `ℳ i (p i)`. -/
theorem mem_multidegreePiece {n : A} {p : {p : ι → A // ∑ i, p i = n}}
    {z : totalDegreePiece ι ℳ n} :
    z ∈ multidegreePiece ℳ n p ↔ (z : ⨂[R] i, M i) ∈
      LinearMap.range (_root_.PiTensorProduct.map fun i ↦ (ℳ i (p.val i)).subtype) := by
  rw [multidegreePiece_def, summand_def, ← LinearMap.range_comp]
  simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Subtype.ext_iff, coe_totalDegreePieceEquiv_symm_lof]

/-- A total-degree piece is the internal direct sum of its parts of the multidegrees with that
sum. -/
theorem isInternal_multidegreePiece (n : A) : DirectSum.IsInternal (multidegreePiece ℳ n) := by
  rw [funext (multidegreePiece_def ℳ n)]
  exact isInternal_summand.map_linearEquiv (totalDegreePieceEquiv ℳ n).symm

section MultidegreeAction

open MulAction

variable (G ι : Type*) {A : Type*} [Group G] [MulAction G ι] [Fintype ι] [AddCommMonoid A] (n : A)

-- The multidegrees of total degree `n`, as a stable subset of `ι → A` under `arrowAction`.
private def multidegreeSubMulAction :
    letI := arrowAction (G := G) (A := ι) (B := A)
    SubMulAction G (ι → A) :=
  letI := arrowAction (G := G) (A := ι) (B := A)
  { carrier := {p | ∑ i, p i = n}
    smul_mem' := fun g p hp ↦ (Equiv.sum_comp (toPerm g⁻¹) p).trans hp }

/-- A group `G` acting on `ι` acts on the multidegrees `p : ι → A` of total degree `n` by
`(g • p) i = p (g⁻¹ • i)`. This is not an instance, like `MulAction.arrowAction`, of which it is the
restriction. -/
@[instance_reducible]
def multidegreeAction : MulAction G {p : ι → A // ∑ i, p i = n} :=
  letI := arrowAction (G := G) (A := ι) (B := A)
  -- The index type is the coercion of `multidegreeSubMulAction` to a type, written out.
  inferInstanceAs (MulAction G (multidegreeSubMulAction G ι n))

/-- A group element permutes the entries of a multidegree. -/
theorem multidegreeAction_smul_apply (g : G) (p : {p : ι → A // ∑ i, p i = n}) (i : ι) :
    letI := multidegreeAction G ι n
    (g • p).val i = p.val (g⁻¹ • i) := by
  let := arrowAction (G := G) (A := ι) (B := A)
  exact (congrFun (SubMulAction.val_smul (p := multidegreeSubMulAction G ι n) g p) i).trans
    (arrowAction_smul_apply g p.val i)

/-- If `G` has prime order and acts transitively on `ι`, then the nonconstant multidegrees have
trivial stabilizer. -/
theorem stabilizer_multidegree_eq_bot [IsPretransitive G ι] (hG : (Nat.card G).Prime)
    {p : {p : ι → A // ∑ i, p i = n}} (hp : p.val ∉ Set.range (Function.const ι)) :
    letI := multidegreeAction G ι n
    stabilizer G p = ⊥ := by
  -- Without factors, the only multidegree is constant.
  have : Nonempty ι := not_isEmpty_iff.1 fun _ ↦ hp ⟨0, Subsingleton.elim _ _⟩
  let := arrowAction (G := G) (A := ι) (B := A)
  exact (SubMulAction.stabilizer_of_subMul (p := multidegreeSubMulAction G ι n) p).trans
    (stabilizer_arrowAction_eq_bot_of_prime_card hG hp)

end MultidegreeAction

end TauCeti.PiTensorProduct
