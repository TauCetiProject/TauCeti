/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Oper.Coordinate
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# The action of formal coordinates on functions of opers

Let `(h, e, f)` be an `sl₂` triple in a finite-dimensional Lie algebra `𝔤` over a field `K` of
characteristic zero, and suppose that `𝔤` is the direct sum of the eigenspaces of `ad ρ`, for
`ρ = h / 2`, at the integers. Fix a basis `p` of `ker (ad e)`. The connections
`d/dX + f + ∑ j, q j ⊗ p j` in Drinfeld–Sokolov normal form are given by tuples `q` of Laurent
series, and the functions of these tuples form the topological algebra
`TauCeti.LaurentCoordinateAlgebra ν K`. For a principal triple in the Lie algebra of a group of
adjoint type it is the algebra of functions on the opers on the punctured disc
(`TauCeti.Algebra.AlgebraicGroup.Oper.FunctionAlgebra`).

The change of coordinate of canonical representatives, `IsSl2Triple.operCoordChange`, becomes a
right action `q ↦ q^φ` of the group of formal coordinates on tuples. In terms of a basis `p` of
eigenvectors of `ad ρ` with eigenvalues `d j`, the series `q j` transforms as a differential of
degree `d j + 1`, up to a Schwarzian term along `e`. This file defines the action on tuples over
every commutative `K`-algebra, and the resulting left action `u ↦ u(q^φ)` on functions, by
automorphisms of topological algebras.

## Main definitions

* `IsSl2Triple.operCoordinatesChange`: the map `q ↦ q^φ` on tuples of Laurent series.
* `IsSl2Triple.operFunctionCoordChange`: the automorphism `u ↦ u(q^φ)` of the algebra of functions.

## Main results

* `IsSl2Triple.normalFormCoordinates_connectionCoordChange`: the Drinfeld–Sokolov coordinates of the
  pullback of a connection with coordinates `q` are `q^φ`.
* `IsSl2Triple.sliceConnection_operCoordinatesChange` and
  `IsSl2Triple.operCoordinatesChange_apply_of_mem_eigenspace`: comparison with the change of
  coordinate of canonical representatives, and the formula in homogeneous coordinates.
* `IsSl2Triple.operCoordinatesChange_mul`, `IsSl2Triple.operFunctionCoordChange_mul`: the
  composition laws.
* `IsSl2Triple.eval_operFunctionCoordChange_map`: the values of the action on functions.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §4.2.3 and §4.2.4.
-/

public section

noncomputable section

open HahnSeries LieAlgebra Module TauCeti TauCeti.LaurentCoordinateAlgebra
open scoped LaurentSeries TensorProduct

-- The coefficientwise `K`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace IsSl2Triple

variable {K 𝔤 ν : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] [Fintype ν] {h e f : 𝔤} (t : IsSl2Triple h e f)
  (hρ : DirectSum.IsInternal fun j : ℤ ↦ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace (j : K))
  (p : Basis ν K (ad K 𝔤 e).ker)

/-! ### The action on coordinates -/

section Coordinates

variable {R S : Type*} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

/-- **The change of coordinate of the Drinfeld–Sokolov coordinates of an oper**: `q ↦ q^φ`, where
`q^φ` are the coordinates of the normal form of the pullback of `d/dX + f + ∑ j, q j ⊗ p j` along
the formal coordinate `φ`. In terms of `IsSl2Triple.operCoordChange` it is characterized by
`IsSl2Triple.sliceConnection_operCoordinatesChange`. -/
def operCoordinatesChange (φ : FormalCoordinate R) (q : ν → R⸨X⸩) : ν → R⸨X⸩ :=
  t.normalFormCoordinates (relativeLaurentSeriesDerivation K R) p
    (connectionCoordChange hρ φ (sliceConnection f (fun j ↦ (p j : 𝔤)) q))

/-- The defining formula of the change of coordinate, by the normal form of the pullback. -/
theorem operCoordinatesChange_def (φ : FormalCoordinate R) (q : ν → R⸨X⸩) :
    t.operCoordinatesChange hρ p φ q =
      t.normalFormCoordinates (relativeLaurentSeriesDerivation K R) p
        (connectionCoordChange hρ φ (sliceConnection f (fun j ↦ (p j : 𝔤)) q)) :=
  (rfl)

include t in
private theorem sliceConnection_sub_mem (q : ν → R⸨X⸩) :
    sliceConnection f (fun j ↦ (p j : 𝔤)) q - 1 ⊗ₜ f ∈
      ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange R⸨X⸩ :=
  sliceConnection_sub_mem_baseChange f (fun j ↦ t.ker_ad_e_le_layer_zero (p j).property) q

/-- **The Drinfeld–Sokolov coordinates of a pullback** depend only on those of the connection: if
`d/dX + a` has coordinates `q`, where `a - f` has nonnegative weight, then its pullback along `φ`
has coordinates `q^φ`. -/
theorem normalFormCoordinates_connectionCoordChange (φ : FormalCoordinate R) {a : R⸨X⸩ ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange R⸨X⸩) :
    t.normalFormCoordinates (relativeLaurentSeriesDerivation K R) p
        (connectionCoordChange hρ φ a) =
      t.operCoordinatesChange hρ p φ
        (t.normalFormCoordinates (relativeLaurentSeriesDerivation K R) p a) := by
  -- Both sides are the coordinates of the pullback of the normal form of `d/dX + a`.
  refine t.normalFormCoordinates_eq _ p ?_
  rw [operCoordinatesChange_def, t.sliceConnection_normalFormCoordinates _ p
      (t.connectionCoordChange_sub_mem_layer_zero hρ φ (t.sliceConnection_sub_mem p _)),
    t.sliceConnection_normalFormCoordinates _ p ha, ← t.normalForm_connectionCoordChange hρ φ a]

/-- **Comparison with the action on canonical representatives**: `f + ∑ j, (q^φ) j ⊗ p j` is
`f + Q^φ` for `Q = ∑ j, q j ⊗ p j`, where `Q^φ` is `IsSl2Triple.operCoordChange`. -/
theorem sliceConnection_operCoordinatesChange [Invertible (2 : R)] (φ : FormalCoordinate R)
    (q : ν → R⸨X⸩) :
    sliceConnection f (fun j ↦ (p j : 𝔤)) (t.operCoordinatesChange hρ p φ q) =
      1 ⊗ₜ f + t.operCoordChange hρ φ (∑ j, q j ⊗ₜ (p j : 𝔤)) := by
  rw [operCoordinatesChange_def, t.sliceConnection_normalFormCoordinates _ p
      (t.connectionCoordChange_sub_mem_layer_zero hρ φ (t.sliceConnection_sub_mem p _)),
    sliceConnection_def, t.normalForm_connectionCoordChange_eq_one_tmul_f_add_operCoordChange hρ φ
      (sum_mem fun j _ ↦ Submodule.tmul_mem_baseChange_of_mem _ (p j).property)]

/-- **The action in homogeneous coordinates.** Suppose that `p j` is an eigenvector of `ad ρ` with
eigenvalue `d j`. Then `q j` transforms as a differential of degree `d j + 1`, up to the subtraction
of `(1/2) {φ, X}` times the `j`-th coordinate of `e`. -/
theorem operCoordinatesChange_apply_of_mem_eigenspace [Invertible (2 : R)] (φ : FormalCoordinate R)
    {d : ν → ℤ} (hd : ∀ j, (p j : 𝔤) ∈ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace (d j : K))
    (q : ν → R⸨X⸩) (j : ν) :
    t.operCoordinatesChange hρ p φ q j = LaurentSeries.substFormEquiv (d j + 1) φ (q j) -
      p.repr ⟨e, by simp⟩ j • (HahnSeries.C ⅟(2 : R) * φ.schwarzian) := by
  have he : ∑ j, p.repr ⟨e, by simp⟩ j • (p j : 𝔤) = e := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using
      congrArg Subtype.val (p.sum_repr ⟨e, by simp⟩)
  suffices h : t.operCoordinatesChange hρ p φ q = fun j ↦
      LaurentSeries.substFormEquiv (d j + 1) φ (q j) -
        p.repr ⟨e, by simp⟩ j • (HahnSeries.C ⅟(2 : R) * φ.schwarzian) from congrFun h j
  refine sliceConnection_injective f p ?_
  beta_reduce
  rw [sliceConnection_operCoordinatesChange, t.operCoordChange_sum_tmul hρ φ _ fun j _ ↦ hd j]
  simp only [sliceConnection_def, TensorProduct.sub_tmul, Finset.sum_sub_distrib,
    TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, he]

@[simp]
theorem operCoordinatesChange_one (q : ν → R⸨X⸩) :
    t.operCoordinatesChange hρ p (1 : FormalCoordinate R) q = q := by
  rw [operCoordinatesChange_def, connectionCoordChange_one, Equiv.refl_apply,
    normalFormCoordinates_sliceConnection]

/-- **Changes of coordinate compose contravariantly**: `q^(φ ∘ ψ) = (q^φ)^ψ`. -/
@[simp]
theorem operCoordinatesChange_mul (φ ψ : FormalCoordinate R) (q : ν → R⸨X⸩) :
    t.operCoordinatesChange hρ p (φ * ψ) q =
      t.operCoordinatesChange hρ p ψ (t.operCoordinatesChange hρ p φ q) := by
  rw [operCoordinatesChange_def, connectionCoordChange_mul, Equiv.trans_apply,
    t.normalFormCoordinates_connectionCoordChange hρ p ψ
      (t.connectionCoordChange_sub_mem_layer_zero hρ φ (t.sliceConnection_sub_mem p q)),
    ← operCoordinatesChange_def]

/-- **Naturality of the change of coordinate in the coefficient ring.** -/
theorem map_operCoordinatesChange (g : R →ₐ[K] S) (φ : FormalCoordinate R) (q : ν → R⸨X⸩) (j : ν) :
    (t.operCoordinatesChange hρ p φ q j).map g =
      t.operCoordinatesChange hρ p (FormalCoordinate.map (g : R →+* S) φ)
        (fun j ↦ (q j).map g) j := by
  simp only [← HahnSeries.mapAlgHom_apply, operCoordinatesChange_def]
  rw [← congrFun (t.normalFormCoordinates_map p _ (relativeLaurentSeriesDerivation_mapAlgHom g)
      (t.connectionCoordChange_sub_mem_layer_zero hρ φ (t.sliceConnection_sub_mem p q))) j,
    map_connectionCoordChange, map_sliceConnection]

end Coordinates

/-! ### The action on functions -/

/-- The change of coordinate on functions, as a homomorphism. -/
private def functionSubst (φ : FormalCoordinate K) :
    LaurentCoordinateAlgebra ν K →ₐ[K] LaurentCoordinateAlgebra ν K :=
  pullback (fun N ↦ t.operCoordinatesChange hρ p (FormalCoordinate.map (algebraMap K _) φ)
      (genericTuple ν K N)) (fun _ ↦ exists_isPoleBound _) fun N j ↦ by
    rw [map_operCoordinatesChange, ← FormalCoordinate.map_comp, AlgHom.comp_algebraMap]
    simp only [map_stageRestrict_genericTuple]

private theorem eval_functionSubst (φ : FormalCoordinate K) {S : Type*} [CommRing S] [Algebra K S]
    (q : ν → S⸨X⸩) (hq : ∃ N, IsPoleBound q N) (u : LaurentCoordinateAlgebra ν K) :
    eval q hq (t.functionSubst hρ p φ u) =
      eval (t.operCoordinatesChange hρ p (FormalCoordinate.map (algebraMap K S) φ) q)
        (exists_isPoleBound _) u := by
  obtain ⟨N, hN⟩ := id hq
  rw [functionSubst, eval_pullback _ _ _ hq hN]
  simp only [map_operCoordinatesChange, ← FormalCoordinate.map_comp, AlgHom.comp_algebraMap,
    map_stageEval_genericTuple hN]

private theorem functionSubst_one (u : LaurentCoordinateAlgebra ν K) :
    t.functionSubst hρ p 1 u = u :=
  ext_of_forall_eval_eq fun q hq ↦ by
    simp only [eval_functionSubst, map_one, operCoordinatesChange_one]

private theorem functionSubst_mul (φ ψ : FormalCoordinate K) (u : LaurentCoordinateAlgebra ν K) :
    t.functionSubst hρ p (φ * ψ) u = t.functionSubst hρ p φ (t.functionSubst hρ p ψ u) :=
  ext_of_forall_eval_eq fun q hq ↦ by
    simp only [eval_functionSubst, map_mul, operCoordinatesChange_mul]

/-- **The action of formal coordinates on functions of opers**: the automorphism `u ↦ u(q^φ)` of the
topological algebra of functions of the Drinfeld–Sokolov coordinates `q`, where `q^φ` is
`IsSl2Triple.operCoordinatesChange`. Its values are given by
`IsSl2Triple.eval_operFunctionCoordChange_map`. -/
def operFunctionCoordChange (φ : FormalCoordinate K) :
    LaurentCoordinateAlgebra ν K ≃A[K] LaurentCoordinateAlgebra ν K where
  __ := t.functionSubst hρ p φ
  invFun := t.functionSubst hρ p φ⁻¹
  left_inv u := (t.functionSubst_mul hρ p φ⁻¹ φ u).symm.trans <| by
    rw [inv_mul_cancel, functionSubst_one]
  right_inv u := (t.functionSubst_mul hρ p φ φ⁻¹ u).symm.trans <| by
    rw [mul_inv_cancel, functionSubst_one]
  continuous_toFun := continuous_pullback _ _ _
  continuous_invFun := continuous_pullback _ _ _

/-- **The values of the action**: over a commutative `K`-algebra `S`, the value at `q` of the
function `u` moved by `φ` is the value of `u` at `q^φ`. -/
theorem eval_operFunctionCoordChange_map (φ : FormalCoordinate K) {S : Type*} [CommRing S]
    [Algebra K S] (q : ν → S⸨X⸩) (hq : ∃ N, IsPoleBound q N) (u : LaurentCoordinateAlgebra ν K) :
    eval q hq (t.operFunctionCoordChange hρ p φ u) =
      eval (t.operCoordinatesChange hρ p (FormalCoordinate.map (algebraMap K S) φ) q)
        (exists_isPoleBound _) u :=
  t.eval_functionSubst hρ p φ q hq u

/-- The values of the action at the tuples of Laurent series over `K`. -/
@[simp]
theorem eval_operFunctionCoordChange (φ : FormalCoordinate K) (q : ν → K⸨X⸩)
    (hq : ∃ N, IsPoleBound q N) (u : LaurentCoordinateAlgebra ν K) :
    eval q hq (t.operFunctionCoordChange hρ p φ u) =
      eval (t.operCoordinatesChange hρ p φ q) (exists_isPoleBound _) u := by
  simpa using t.eval_operFunctionCoordChange_map hρ p φ q hq u

@[simp]
theorem operFunctionCoordChange_one : t.operFunctionCoordChange hρ p 1 = .refl K _ :=
  ContinuousAlgEquiv.ext <| funext <| t.functionSubst_one hρ p

/-- **Formal coordinates act on functions of opers from the left**: `φ ∘ ψ` acts by `ψ` followed by
`φ`. -/
@[simp]
theorem operFunctionCoordChange_mul (φ ψ : FormalCoordinate K) :
    t.operFunctionCoordChange hρ p (φ * ψ) =
      (t.operFunctionCoordChange hρ p ψ).trans (t.operFunctionCoordChange hρ p φ) :=
  ContinuousAlgEquiv.ext <| funext <| t.functionSubst_mul hρ p φ ψ

@[simp]
theorem operFunctionCoordChange_symm (φ : FormalCoordinate K) :
    (t.operFunctionCoordChange hρ p φ).symm = t.operFunctionCoordChange hρ p φ⁻¹ :=
  ContinuousAlgEquiv.ext <| funext fun _ ↦ (rfl)

end IsSl2Triple
