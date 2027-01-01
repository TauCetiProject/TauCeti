/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Zhu.Ideal
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Algebra.Equiv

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
* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.lift`: the algebra homomorphism `A(V) → B`
  induced by a linear map `V → B` that kills `O(V)` and is multiplicative and unital for `*`.

## Main results

* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.mk_zhuStar`: `[u * v] = [u] [v]`.
* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.mk_vacuum`: `[1]` is the unit.
* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.algebraMap_apply`: the scalar map is
  `c ↦ [c 1]`.
* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.lift_mk`,
  `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.algHom_ext` and
  `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.algEquiv_ext`: the universal property of `A(V)`.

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
def ZhuAlgebra : Type _ :=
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

/-- The circle product `u ∘ v` has class zero in Zhu's algebra. -/
@[simp]
theorem mk_zhuCircle (u v : V) : mk A (A.zhuCircle u v) = 0 :=
  mk_eq_zero_iff.mpr (A.zhuCircle_mem_zhuCircleSpan u v)

/-- The kernel of the quotient map is `O(V)`. -/
@[simp]
theorem ker_mk : LinearMap.ker (mk A) = A.zhuCircleSpan :=
  A.zhuCircleSpan.ker_mkQ

variable (A) in
/-- (Implementation detail) Zhu's product descended to `A(V)` with `LinearMap.liftQ₂`, as a
bilinear map. It is the multiplication of Zhu's algebra. -/
def mul : A.ZhuAlgebra →ₗ[K] A.ZhuAlgebra →ₗ[K] A.ZhuAlgebra :=
  (LinearMap.liftQ₂ A.zhuCircleSpan A.zhuCircleSpan (A.zhuStar.compr₂ A.zhuCircleSpan.mkQ)
    (fun _ hx ↦ LinearMap.ext fun w ↦ by
      rw [LinearMap.compr₂_apply, Submodule.mkQ_apply, LinearMap.zero_apply,
        Submodule.Quotient.mk_eq_zero]
      exact A.zhuStar_mem_zhuCircleSpan_right hx w)
    (fun _ hx ↦ LinearMap.ext fun u ↦ by
      rw [LinearMap.flip_apply, LinearMap.compr₂_apply, Submodule.mkQ_apply,
        LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
      exact A.zhuStar_mem_zhuCircleSpan_left u hx) :
    V ⧸ A.zhuCircleSpan →ₗ[K] V ⧸ A.zhuCircleSpan →ₗ[K] V ⧸ A.zhuCircleSpan)

instance : Mul A.ZhuAlgebra :=
  ⟨fun x y ↦ mul A x y⟩

/-- The bilinear map `ZhuAlgebra.mul` is the multiplication of Zhu's algebra. -/
@[simp]
theorem mul_apply (x y : A.ZhuAlgebra) : mul A x y = x * y :=
  (rfl)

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
    left_distrib := fun x y z ↦ map_add (mul A x) y z
    right_distrib := fun x y z ↦ LinearMap.map_add₂ (mul A) x y z
    zero_mul := fun x ↦ LinearMap.map_zero₂ (mul A) x
    mul_zero := fun x ↦ map_zero (mul A x) }

instance : Algebra K A.ZhuAlgebra :=
  Algebra.ofModule (fun c x y ↦ LinearMap.map_smul₂ (mul A) c x y)
    (fun c x y ↦ map_smul (mul A x) c y)

/-- The scalar map of Zhu's algebra is `c ↦ [c 1]`. -/
theorem algebraMap_apply (c : K) : algebraMap K A.ZhuAlgebra c = mk A (c • A.vacuum) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, mk_vacuum]

section Lift

variable {B : Type*} [Semiring B] [Algebra K B]

variable (A) in
/-- **The universal property of Zhu's algebra.** A linear map `f : V → B` into a `K`-algebra that
vanishes on the circle products, sends Zhu's product to the product of `B` and sends the vacuum to
`1` descends to an algebra homomorphism `A(V) → B`, `[u] ↦ f u`. -/
def lift (f : V →ₗ[K] B) (hO : ∀ u v, f (A.zhuCircle u v) = 0)
    (hstar : ∀ u v, f (A.zhuStar u v) = f u * f v) (hvac : f A.vacuum = 1) :
    A.ZhuAlgebra →ₐ[K] B :=
  -- A `K`-module is an additive group, as `Submodule.liftQ` requires.
  letI := Module.addCommMonoidToAddCommGroup K (M := B)
  AlgHom.ofLinearMap
    (A.zhuCircleSpan.liftQ f (A.zhuCircleSpan_le_iff.2 fun u v ↦ LinearMap.mem_ker.2 (hO u v)))
    hvac (fun x y ↦ by
      induction x using induction_on with | h u =>
      induction y using induction_on with | h v =>
      exact hstar u v)

/-- The lift of `f` sends the class of a state `u` to `f u`. -/
@[simp]
theorem lift_mk (f : V →ₗ[K] B) (hO : ∀ u v, f (A.zhuCircle u v) = 0)
    (hstar : ∀ u v, f (A.zhuStar u v) = f u * f v) (hvac : f A.vacuum = 1) (u : V) :
    lift A f hO hstar hvac (mk A u) = f u :=
  (rfl)

/-- Algebra homomorphisms out of Zhu's algebra agree once they agree on the classes of states. -/
@[ext]
theorem algHom_ext {f g : A.ZhuAlgebra →ₐ[K] B} (h : ∀ u, f (mk A u) = g (mk A u)) : f = g :=
  AlgHom.ext fun x ↦ induction_on x h

/-- Algebra equivalences out of Zhu's algebra agree once they agree on the classes of states. -/
@[ext]
theorem algEquiv_ext {f g : A.ZhuAlgebra ≃ₐ[K] B} (h : ∀ u, f (mk A u) = g (mk A u)) : f = g :=
  AlgEquiv.ext fun x ↦ induction_on x h

end Lift

end ZhuAlgebra

end TauCeti.VertexOperatorAlgebraAxioms
