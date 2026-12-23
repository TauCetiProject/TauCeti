/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Zhu.Ideal
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.Algebra.Algebra.Defs

/-!
# Zhu's algebra

Let `V` be a vertex operator algebra over a field `K` of characteristic zero. Zhu's algebra is the
quotient `A(V) = V / O(V)` by the span of the circle products `u ∘ v`. Since `O(V)` is a two-sided
ideal for Zhu's product `*` and `*` is associative modulo `O(V)`
(`TauCeti.Algebra.Vertex.Zhu.Ideal`), the product descends to an associative product on `A(V)`
with `[u] [v] = [u * v]`. The vacuum class `[1]` is its unit, so `A(V)` is a `K`-algebra whose
scalar map is `c ↦ [c 1]`. Weights may be negative: no positivity of the grading is used.

## Main definitions

* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra`: Zhu's algebra `A(V) = V / O(V)`, with its
  `Ring` and `Algebra K` structures.
* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.mk`: the quotient map `V → A(V)`.

## Main results

* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.mk_zhuStar`: `[u * v] = [u] [v]`.
* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.mk_vacuum`: `[1]` is the unit.
* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.algebraMap_apply`: the scalar map is
  `c ↦ [c 1]`.

## References

* Y. Zhu, *Modular invariance of characters of vertex operator algebras*, J. Amer. Math. Soc. 9
  (1996), 237–302, Theorem 2.1.1.
* C. Dong, H. Li, G. Mason, *Vertex operator algebras and associative algebras*, J. Algebra 206
  (1998), 67–96, Theorem 2.3.
-/

public section

noncomputable section

namespace TauCeti.VertexOperatorAlgebraAxioms

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (A : VertexOperatorAlgebraAxioms K V)

/-- **Zhu's algebra** `A(V) = V / O(V)`: the quotient of the state space by the span of the circle
products, with the product descended from Zhu's product `*`. -/
@[expose] def ZhuAlgebra : Type _ :=
  V ⧸ A.zhuCircleSpan

namespace ZhuAlgebra

instance : AddCommGroup A.ZhuAlgebra :=
  inferInstanceAs (AddCommGroup (V ⧸ A.zhuCircleSpan))

instance : Module K A.ZhuAlgebra :=
  inferInstanceAs (Module K (V ⧸ A.zhuCircleSpan))

/-- The quotient map `V → A(V)`, `u ↦ [u]`. -/
def mk : V →ₗ[K] A.ZhuAlgebra :=
  A.zhuCircleSpan.mkQ

variable {A}

/-- Every element of Zhu's algebra is the class of a state. -/
theorem mk_surjective : Function.Surjective (mk A) :=
  A.zhuCircleSpan.mkQ_surjective

/-- Induction on the classes of states. -/
@[elab_as_elim]
theorem induction_on {P : A.ZhuAlgebra → Prop} (x : A.ZhuAlgebra) (h : ∀ u, P (mk A u)) : P x :=
  Submodule.Quotient.induction_on _ x h

/-- Two states have the same class exactly when their difference lies in `O(V)`. -/
theorem mk_eq_mk_iff {u v : V} : mk A u = mk A v ↔ u - v ∈ A.zhuCircleSpan :=
  Submodule.Quotient.eq _

/-- A state has class zero exactly when it lies in `O(V)`. -/
@[simp]
theorem mk_eq_zero_iff {u : V} : mk A u = 0 ↔ u ∈ A.zhuCircleSpan :=
  Submodule.Quotient.mk_eq_zero _

/-- The kernel of the quotient map is `O(V)`. -/
@[simp]
theorem ker_mk : LinearMap.ker (mk A) = A.zhuCircleSpan :=
  A.zhuCircleSpan.ker_mkQ

instance : Mul A.ZhuAlgebra :=
  ⟨fun x y ↦ (LinearMap.liftQ₂ A.zhuCircleSpan A.zhuCircleSpan
    (A.zhuStar.compr₂ A.zhuCircleSpan.mkQ)
    (fun _ hx ↦ LinearMap.ext fun w ↦ by
      rw [LinearMap.compr₂_apply, Submodule.mkQ_apply, LinearMap.zero_apply,
        Submodule.Quotient.mk_eq_zero]
      exact A.zhuStar_mem_zhuCircleSpan_right hx w)
    (fun _ hx ↦ LinearMap.ext fun u ↦ by
      rw [LinearMap.flip_apply, LinearMap.compr₂_apply, Submodule.mkQ_apply,
        LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
      exact A.zhuStar_mem_zhuCircleSpan_left u hx) :
    V ⧸ A.zhuCircleSpan →ₗ[K] V ⧸ A.zhuCircleSpan →ₗ[K] V ⧸ A.zhuCircleSpan) x y⟩

instance : One A.ZhuAlgebra :=
  ⟨mk A A.vacuum⟩

/-- The class of Zhu's product is the product of the classes: `[u * v] = [u] [v]`. -/
@[simp]
theorem mk_zhuStar (u v : V) : mk A (A.zhuStar u v) = mk A u * mk A v :=
  (rfl)

/-- The vacuum class is the unit of Zhu's algebra. -/
@[simp]
theorem mk_vacuum : mk A A.vacuum = 1 :=
  (rfl)

instance : Ring A.ZhuAlgebra :=
  { (inferInstance : AddCommGroup A.ZhuAlgebra) with
    mul_assoc := fun x y z ↦ by
      induction x using induction_on with | h u =>
      induction y using induction_on with | h v =>
      induction z using induction_on with | h w =>
      simpa only [← mk_zhuStar, mk_eq_mk_iff] using
        A.zhuStar_zhuStar_sub_zhuStar_zhuStar_mem_zhuCircleSpan u v w
    one_mul := fun x ↦ by
      induction x using induction_on with | h v =>
      rw [← mk_vacuum, ← mk_zhuStar, zhuStar_vacuum_left]
    mul_one := fun x ↦ by
      induction x using induction_on with | h u =>
      rw [← mk_vacuum, ← mk_zhuStar, zhuStar_vacuum_right]
    left_distrib := fun x y z ↦ by
      induction x using induction_on with | h u =>
      induction y using induction_on with | h v =>
      induction z using induction_on with | h w =>
      rw [← map_add, ← mk_zhuStar, ← mk_zhuStar, ← mk_zhuStar, map_add, map_add]
    right_distrib := fun x y z ↦ by
      induction x using induction_on with | h u =>
      induction y using induction_on with | h v =>
      induction z using induction_on with | h w =>
      rw [← map_add, ← mk_zhuStar, ← mk_zhuStar, ← mk_zhuStar, map_add, LinearMap.add_apply,
        map_add]
    zero_mul := fun x ↦ by
      induction x using induction_on with | h u =>
      rw [← map_zero (mk A), ← mk_zhuStar, map_zero, LinearMap.zero_apply, map_zero]
    mul_zero := fun x ↦ by
      induction x using induction_on with | h u =>
      rw [← map_zero (mk A), ← mk_zhuStar, map_zero, map_zero] }

instance : Algebra K A.ZhuAlgebra :=
  Algebra.ofModule
    (fun c x y ↦ by
      induction x using induction_on with | h u =>
      induction y using induction_on with | h v =>
      rw [← map_smul, ← mk_zhuStar, ← mk_zhuStar, map_smul, LinearMap.smul_apply, map_smul])
    (fun c x y ↦ by
      induction x using induction_on with | h u =>
      induction y using induction_on with | h v =>
      rw [← map_smul, ← mk_zhuStar, ← mk_zhuStar, map_smul, map_smul])

/-- The scalar map of Zhu's algebra is `c ↦ [c 1]`. -/
theorem algebraMap_apply (c : K) : algebraMap K A.ZhuAlgebra c = mk A (c • A.vacuum) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, mk_vacuum]

end ZhuAlgebra

end TauCeti.VertexOperatorAlgebraAxioms
