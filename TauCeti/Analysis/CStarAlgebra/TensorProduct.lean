/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.Star.TensorProduct
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import TauCeti.Analysis.CStarAlgebra.Completion
public import TauCeti.Analysis.Normed.Ring.Completion
public import TauCeti.Algebra.Star.TensorProductLift
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.CStarAlgebra.Quotient
import TauCeti.Topology.Algebra.Module.Span
import TauCeti.Topology.Algebra.NonUnitalStarAlgebra

/-!
# The C*-tensor product with respect to a C*-norm

Let `A` and `B` be (possibly non-unital) C*-algebras. A **C*-norm** on the algebraic tensor
product `A ⊗[ℂ] B` (`TauCeti.CStarTensorNorm A B`) is a norm that is submultiplicative and
satisfies the C*-inequality `N x ^ 2 ≤ N (x⋆ x)`. With such a norm, `A ⊗[ℂ] B` is a normed
star algebra satisfying the C*-identity (`TauCeti.CStarTensorAlgebra N`, a type synonym of
`A ⊗[ℂ] B`); in particular `N` is star-invariant (`TauCeti.CStarTensorNorm.map_star_eq_map`) and
satisfies the C*-identity `N (x⋆ x) = N x ^ 2` (`TauCeti.CStarTensorNorm.map_star_mul_self`).
Its completion is the **C*-tensor product** `TauCeti.CStarTensorProduct N` (written A ⊗_N B in
the literature; this file declares no notation for it), a C*-algebra, with the star
homomorphism `TauCeti.CStarTensorProduct.of N : A ⊗[ℂ] B → TauCeti.CStarTensorProduct N`, which
is injective, isometric for `N` and has dense range. A star homomorphism `A ⊗[ℂ] B → C` into a
C*-algebra bounded by `N` extends to `TauCeti.CStarTensorProduct N`
(`TauCeti.CStarTensorProduct.extend`), isometrically and injectively if it preserves `N`, and
surjectively if it has dense range. For C*-norms `N` on `A ⊗[ℂ] B` and `N'` on `B ⊗[ℂ] A`
that agree under the flip, the flip `a ⊗ b ↦ b ⊗ a` extends to a star isomorphism
`TauCeti.CStarTensorProduct.comm : CStarTensorProduct N ≃ CStarTensorProduct N'`.
A linear map `A ⊗[ℂ] B → E` into a Banach space bounded by a
multiple of `N` extends to a continuous linear map on `TauCeti.CStarTensorProduct N`
(`TauCeti.CStarTensorProduct.extendLinear`).

If `N` satisfies the cross-norm bound `N (a ⊗ b) ≤ ‖a‖ ‖b‖`, then `a ↦ a ⊗ b` and `b ↦ a ⊗ b` are
continuous, so a continuous linear map out of `TauCeti.CStarTensorProduct N` takes values in a
closed submodule once it does on `a ⊗ b` for `a` and `b` in densely spanning sets
(`TauCeti.CStarTensorProduct.apply_mem_of_forall_tmul_mem`), and maps out of an iterated tensor
product are determined by their values on `(a ⊗ b) ⊗ c`, respectively `a ⊗ (b ⊗ c)`.

The maximal and minimal tensor products `TauCeti.MaxTensorProduct A B` and
`TauCeti.MinTensorProduct A B` are the cases of the maximal and minimal norms.

## Main declarations

* `TauCeti.CStarTensorNorm A B`: C*-norms on `A ⊗[ℂ] B`.
* `TauCeti.CStarTensorAlgebra N`: `A ⊗[ℂ] B` with the norm `N`, with the star algebra isomorphism
  `TauCeti.CStarTensorAlgebra.equiv N` from `A ⊗[ℂ] B`.
* `TauCeti.CStarTensorProduct N`: its completion, a C*-algebra.
* `TauCeti.CStarTensorProduct.of`, `TauCeti.CStarTensorProduct.norm_of`,
  `TauCeti.CStarTensorProduct.of_injective`, `TauCeti.CStarTensorProduct.denseRange_of`,
  `TauCeti.CStarTensorProduct.topologicalClosure_adjoin_tmul`,
  `TauCeti.CStarTensorProduct.starAlgHom_ext`,
  `TauCeti.CStarTensorProduct.continuousLinearMap_ext`.
* `TauCeti.CStarTensorProduct.extend`: extension of star homomorphisms bounded by `N`, with
  `TauCeti.CStarTensorProduct.extend_injective` and `TauCeti.CStarTensorProduct.extend_surjective`.
* `TauCeti.CStarTensorProduct.commHom`, `TauCeti.CStarTensorProduct.comm`: the flip, for a pair
  of C*-norms that agree under the flip.
* `TauCeti.CStarTensorProduct.extendLinear`: extension of linear maps `A ⊗[ℂ] B → E` into a
  Banach space bounded by a multiple of `N`.
* `TauCeti.CStarTensorProduct.apply_mem_of_forall_tmul_mem`: the closed-submodule criterion
  on elementary tensors from densely spanning sets.
* `TauCeti.CStarTensorProduct.starAlgHom_ext_threefold`,
  `TauCeti.CStarTensorProduct.continuousLinearMap_ext_threefold` and their primed versions: maps
  out of iterated C*-tensor products agreeing on `(a ⊗ b) ⊗ c`, respectively `a ⊗ (b ⊗ c)`, are
  equal.

## References

* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  II.9.1–II.9.2.
-/

public section

noncomputable section

open UniformSpace TensorProduct

universe u v

namespace TauCeti

variable (A : Type u) (B : Type v) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- A **C*-norm** on the algebraic tensor product `A ⊗[ℂ] B`: a norm that is submultiplicative
and satisfies the C*-inequality `N x ^ 2 ≤ N (x⋆ x)`. Star-invariance and the C*-identity
`N (x⋆ x) = N x ^ 2` follow (`TauCeti.CStarTensorNorm.map_star_eq_map`,
`TauCeti.CStarTensorNorm.map_star_mul_self`). Its completion is the C*-tensor product
`TauCeti.CStarTensorProduct N`. -/
structure CStarTensorNorm extends RingNorm (A ⊗[ℂ] B) where
  /-- A C*-norm is absolutely homogeneous. -/
  smul' (c : ℂ) (x : A ⊗[ℂ] B) : toFun (c • x) = ‖c‖ * toFun x
  /-- A C*-norm satisfies the C*-inequality. -/
  star_mul_self_le' (x : A ⊗[ℂ] B) : toFun x ^ 2 ≤ toFun (star x * x)

namespace CStarTensorNorm

variable {A B}

instance : FunLike (CStarTensorNorm A B) (A ⊗[ℂ] B) ℝ where
  coe N := N.toRingNorm
  coe_injective N N' h := by
    cases N
    cases N'
    congr
    exact DFunLike.coe_injective h

/-- A C*-norm is a ring norm, so the generic `RingNormClass` API applies to it. -/
instance : RingNormClass (CStarTensorNorm A B) (A ⊗[ℂ] B) ℝ where
  map_zero N := map_zero N.toRingNorm
  map_add_le_add N := map_add_le_add N.toRingNorm
  map_mul_le_mul N := map_mul_le_mul N.toRingNorm
  map_neg_eq_map N := map_neg_eq_map N.toRingNorm
  eq_zero_of_map_eq_zero N := eq_zero_of_map_eq_zero N.toRingNorm

/-- The underlying ring norm of a C*-norm has the same values. -/
@[simp]
theorem coe_toRingNorm (N : CStarTensorNorm A B) : ⇑N.toRingNorm = N :=
  (rfl)

/-- Two C*-norms with the same values are equal. -/
@[ext]
theorem ext {N N' : CStarTensorNorm A B} (h : ∀ x, N x = N' x) : N = N' :=
  DFunLike.ext N N' h

/-- A C*-norm is absolutely homogeneous. -/
theorem map_smul_eq_mul (N : CStarTensorNorm A B) (c : ℂ) (x : A ⊗[ℂ] B) :
    N (c • x) = ‖c‖ * N x :=
  N.smul' c x

/-- A C*-norm satisfies the C*-inequality. -/
theorem sq_le_map_star_mul_self (N : CStarTensorNorm A B) (x : A ⊗[ℂ] B) :
    N x ^ 2 ≤ N (star x * x) :=
  N.star_mul_self_le' x

end CStarTensorNorm

variable {A B}

/-- The algebraic tensor product `A ⊗[ℂ] B` with a C*-norm `N`. Its completion is the C*-tensor
product `TauCeti.CStarTensorProduct N`. Use `TauCeti.CStarTensorAlgebra.equiv N` to pass to and
from `A ⊗[ℂ] B`. -/
@[expose] def CStarTensorAlgebra (_N : CStarTensorNorm A B) : Type (max u v) :=
  A ⊗[ℂ] B

namespace CStarTensorAlgebra

variable (N : CStarTensorNorm A B)

instance : NonUnitalRing (CStarTensorAlgebra N) :=
  inferInstanceAs (NonUnitalRing (A ⊗[ℂ] B))

instance : Module ℂ (CStarTensorAlgebra N) :=
  inferInstanceAs (Module ℂ (A ⊗[ℂ] B))

instance : IsScalarTower ℂ (CStarTensorAlgebra N) (CStarTensorAlgebra N) :=
  inferInstanceAs (IsScalarTower ℂ (A ⊗[ℂ] B) (A ⊗[ℂ] B))

instance : SMulCommClass ℂ (CStarTensorAlgebra N) (CStarTensorAlgebra N) :=
  inferInstanceAs (SMulCommClass ℂ (A ⊗[ℂ] B) (A ⊗[ℂ] B))

instance : StarRing (CStarTensorAlgebra N) :=
  inferInstanceAs (StarRing (A ⊗[ℂ] B))

instance : StarModule ℂ (CStarTensorAlgebra N) :=
  inferInstanceAs (StarModule ℂ (A ⊗[ℂ] B))

/-- Regard an element of `A ⊗[ℂ] B` as an element with the norm `N`: the identity of the
underlying star algebra. -/
def equiv : A ⊗[ℂ] B ≃⋆ₐ[ℂ] CStarTensorAlgebra N where
  __ := Equiv.refl _
  map_mul' _ _ := (rfl)
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)
  map_star' _ := (rfl)

/-- The norm `N` makes `A ⊗[ℂ] B` a normed group. -/
instance : NormedAddCommGroup (CStarTensorAlgebra N) :=
  @AddGroupNorm.toNormedAddCommGroup (CStarTensorAlgebra N) _ N.toAddGroupNorm

variable {N}

/-- The norm of an element of `TauCeti.CStarTensorAlgebra N` is the norm `N` of the underlying
element of `A ⊗[ℂ] B`. -/
theorem norm_def (x : CStarTensorAlgebra N) : ‖x‖ = N ((equiv N).symm x) :=
  (rfl)

@[simp]
theorem norm_equiv (x : A ⊗[ℂ] B) : ‖equiv N x‖ = N x :=
  (rfl)

instance : NormedSpace ℂ (CStarTensorAlgebra N) where
  __ : Module ℂ (CStarTensorAlgebra N) := inferInstance
  norm_smul_le c x := by
    rw [norm_def, norm_def, map_smul]
    exact (N.map_smul_eq_mul c _).le

/-- A C*-norm is submultiplicative, so `TauCeti.CStarTensorAlgebra N` is a normed ring. -/
instance : NonUnitalNormedRing (CStarTensorAlgebra N) where
  __ : NormedAddCommGroup (CStarTensorAlgebra N) := inferInstance
  __ : NonUnitalRing (CStarTensorAlgebra N) := inferInstance
  norm_mul_le x y := by
    rw [norm_def, norm_def, norm_def, map_mul]
    exact map_mul_le_mul N _ _

/-- A C*-norm satisfies the C*-inequality, so `TauCeti.CStarTensorAlgebra N` is a C*-ring. -/
instance : CStarRing (CStarTensorAlgebra N) where
  norm_mul_self_le x := by
    rw [norm_def, norm_def, map_mul, map_star, ← sq]
    exact N.sq_le_map_star_mul_self _

end CStarTensorAlgebra

namespace CStarTensorNorm

open CStarTensorAlgebra

/-- A C*-norm is star-invariant. -/
@[simp]
theorem map_star_eq_map (N : CStarTensorNorm A B) (x : A ⊗[ℂ] B) : N (star x) = N x := by
  rw [← norm_equiv, StarHomClass.map_star, norm_star, norm_equiv]

/-- A C*-norm satisfies the C*-identity. -/
theorem map_star_mul_self (N : CStarTensorNorm A B) (x : A ⊗[ℂ] B) :
    N (star x * x) = N x ^ 2 := by
  rw [← norm_equiv, map_mul, StarHomClass.map_star, CStarRing.norm_star_mul_self, norm_equiv, sq]

/-- If the flip `A ⊗[ℂ] B → B ⊗[ℂ] A` carries `N'` back to `N`, then so does the flip
`B ⊗[ℂ] A → A ⊗[ℂ] B` with the roles of `N` and `N'` exchanged. -/
theorem apply_comm_of_apply_comm {N : CStarTensorNorm A B} {N' : CStarTensorNorm B A}
    (h : ∀ x, N' (TensorProduct.comm ℂ A B x) = N x) (y : B ⊗[ℂ] A) :
    N (TensorProduct.comm ℂ B A y) = N' y := by
  rw [← h, TensorProduct.comm_comm]

end CStarTensorNorm

open CStarTensorAlgebra

/-- The **C*-tensor product** of C*-algebras `A` and `B` with respect to a C*-norm `N`: the
completion of the algebraic tensor product `A ⊗[ℂ] B` in `N`. It is a C*-algebra, and the
canonical map `TauCeti.CStarTensorProduct.of N` from `A ⊗[ℂ] B` is injective and isometric with
dense range. -/
@[expose] def CStarTensorProduct (N : CStarTensorNorm A B) : Type (max u v) :=
  Completion (CStarTensorAlgebra N)

namespace CStarTensorProduct

open scoped _root_.CStarAlgebra

variable (N : CStarTensorNorm A B)

/-- The completion of `A ⊗[ℂ] B` in a C*-norm is a C*-algebra. -/
instance : NonUnitalCStarAlgebra (Completion (CStarTensorAlgebra N)) where
  toCStarRing := Completion.cstarRing fun x ↦ (CStarRing.norm_star_mul_self (x := x)).ge

/-- The C*-tensor product is a C*-algebra. -/
instance : NonUnitalCStarAlgebra (CStarTensorProduct N) :=
  inferInstanceAs (NonUnitalCStarAlgebra (Completion (CStarTensorAlgebra N)))

/-- The canonical star homomorphism `A ⊗[ℂ] B → CStarTensorProduct N`. -/
def of : A ⊗[ℂ] B →⋆ₙₐ[ℂ] CStarTensorProduct N :=
  (Completion.coeNonUnitalStarAlgHom ℂ).comp (equiv N).toNonUnitalStarAlgHom

variable {N}

/-- The image of `x` under the completion map of `TauCeti.CStarTensorAlgebra N` is `of N x`. -/
@[simp]
theorem coe_equiv_eq_of (x : A ⊗[ℂ] B) :
    ((equiv N x : Completion (CStarTensorAlgebra N)) : CStarTensorProduct N) = of N x :=
  (congrFun (Completion.coe_coeNonUnitalStarAlgHom ℂ) (equiv N x)).symm

/-- The norm of the image of `x` in `CStarTensorProduct N` is `N x`. -/
@[simp]
theorem norm_of (x : A ⊗[ℂ] B) : ‖of N x‖ = N x := by
  rw [← coe_equiv_eq_of]
  exact Completion.norm_coe (equiv N x)

/-- The canonical map `A ⊗[ℂ] B → CStarTensorProduct N` is injective. -/
theorem of_injective : Function.Injective (of N) :=
  (injective_iff_map_eq_zero (of N)).2 fun x hx ↦
    eq_zero_of_map_eq_zero N ((norm_of x).symm.trans (by rw [hx, norm_zero]))

/-- `A ⊗[ℂ] B` is dense in `CStarTensorProduct N`. -/
theorem denseRange_of : DenseRange (of N) := by
  rw [show ⇑(of N) =
      fun x ↦ ((equiv N x : Completion (CStarTensorAlgebra N)) : CStarTensorProduct N) from
    funext fun x ↦ (coe_equiv_eq_of x).symm]
  exact Completion.denseRange_coe.comp (equiv N).surjective.denseRange (Completion.continuous_coe _)

/-- The elementary tensors `a ⊗ b` generate `CStarTensorProduct N` as a C*-algebra. -/
theorem topologicalClosure_adjoin_tmul :
    (NonUnitalStarAlgebra.adjoin ℂ
      (Set.range fun p : A × B ↦ of N (p.1 ⊗ₜ p.2))).topologicalClosure = ⊤ := by
  refine eq_top_iff.2 fun u _ ↦ closure_mono ?_ (denseRange_of u)
  rintro _ ⟨x, rfl⟩
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨(a, b), rfl⟩
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

open Filter Topology in
/-- Pointwise convergence of star homomorphisms on elementary tensors implies pointwise
convergence on the entire C⋆-tensor product. -/
theorem _root_.NonUnitalStarAlgHom.tendsto_of_tmul {D : Type*} [NonUnitalCStarAlgebra D]
    {ι : Type*} {l : Filter ι} {f : ι → CStarTensorProduct N →⋆ₙₐ[ℂ] D}
    {g : CStarTensorProduct N →⋆ₙₐ[ℂ] D}
    (h : ∀ a b, Tendsto (fun i ↦ f i (of N (a ⊗ₜ b))) l (𝓝 (g (of N (a ⊗ₜ b)))))
    (x : CStarTensorProduct N) : Tendsto (fun i ↦ f i x) l (𝓝 (g x)) := by
  refine NonUnitalStarAlgHom.tendsto_of_dense_adjoin
    (s := Set.range fun p : A × B ↦ of N (p.1 ⊗ₜ p.2)) ?_ ?_ x
  · rw [dense_iff_closure_eq, ← NonUnitalStarSubalgebra.coe_topologicalClosure,
      topologicalClosure_adjoin_tmul]
    simp
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    exact h a b

/-- To prove a closed property of every element of `CStarTensorProduct N`, it suffices to prove
it on `A ⊗[ℂ] B`. -/
@[elab_as_elim]
theorem induction_on {p : CStarTensorProduct N → Prop} (x : CStarTensorProduct N)
    (hp : IsClosed {x | p x}) (ih : ∀ x, p (of N x)) : p x :=
  Completion.induction_on (p := p) x hp fun y ↦ by
    have h := ih ((equiv N).symm y)
    rwa [← coe_equiv_eq_of, StarAlgEquiv.apply_symm_apply] at h

/-- Star homomorphisms from `CStarTensorProduct N` into a C*-algebra are determined by their
values on the elementary tensors `a ⊗ b`. -/
@[ext]
theorem starAlgHom_ext {C : Type*} [NonUnitalCStarAlgebra C]
    {φ ψ : CStarTensorProduct N →⋆ₙₐ[ℂ] C} (h : ∀ a b, φ (of N (a ⊗ₜ b)) = ψ (of N (a ⊗ₜ b))) :
    φ = ψ := by
  refine NonUnitalStarAlgHom.ext fun x ↦ induction_on x (isClosed_eq (map_continuous φ)
    (map_continuous ψ)) fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact h a b
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- If a star homomorphism `φ` out of `CStarTensorProduct N` sends every elementary tensor to an
element commuting with `y`, then every value of `φ` commutes with `y`. -/
theorem commute_of_forall_tmul {D F : Type*} [NonUnitalCStarAlgebra D]
    [FunLike F (CStarTensorProduct N) D] [NonUnitalAlgHomClass F ℂ (CStarTensorProduct N) D]
    [StarHomClass F (CStarTensorProduct N) D] (φ : F) {y : D}
    (h : ∀ a b, Commute (φ (of N (a ⊗ₜ b))) y) (x : CStarTensorProduct N) : Commute (φ x) y := by
  induction x using induction_on with
  | hp =>
    exact isClosed_eq ((map_continuous φ).mul continuous_const)
      (continuous_const.mul (map_continuous φ))
  | ih t =>
    induction t using TensorProduct.inductionOn with
    | tmul a b => exact h a b
    | add t t' ht ht' => simpa using ht.add_left ht'

/-- Continuous linear maps out of `CStarTensorProduct N` into a Hausdorff space are determined by
their values on the elementary tensors `a ⊗ b`. -/
@[ext]
theorem continuousLinearMap_ext {E : Type*} [TopologicalSpace E] [T2Space E] [AddCommMonoid E]
    [Module ℂ E] {f g : CStarTensorProduct N →L[ℂ] E}
    (h : ∀ a b, f (of N (a ⊗ₜ b)) = g (of N (a ⊗ₜ b))) : f = g := by
  refine ContinuousLinearMap.ext fun u ↦ induction_on u (isClosed_eq (map_continuous f)
    (map_continuous g)) fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact h a b
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

section CrossNorm

/-! ### Cross-norm bounds and elementary tensors -/

/-- If `N (a ⊗ b) ≤ ‖a‖ ‖b‖`, then `a ↦ a ⊗ b` is continuous from `A` into
`CStarTensorProduct N`. -/
theorem continuous_of_tmul_left (hN : ∀ a b, N (a ⊗ₜ b) ≤ ‖a‖ * ‖b‖) (b : B) :
    Continuous fun a : A ↦ of N (a ⊗ₜ b) := by
  let g : A →+ CStarTensorProduct N :=
    (of N : A ⊗[ℂ] B →+ CStarTensorProduct N).comp ((TensorProduct.mk ℂ A B).flip b).toAddMonoidHom
  exact AddMonoidHomClass.continuous_of_bound g ‖b‖ fun a ↦ by
    simpa [g, mul_comm] using hN a b

/-- If `N (a ⊗ b) ≤ ‖a‖ ‖b‖`, then `b ↦ a ⊗ b` is continuous from `B` into
`CStarTensorProduct N`. -/
theorem continuous_of_tmul_right (hN : ∀ a b, N (a ⊗ₜ b) ≤ ‖a‖ * ‖b‖) (a : A) :
    Continuous fun b : B ↦ of N (a ⊗ₜ b) := by
  let g : B →+ CStarTensorProduct N :=
    (of N : A ⊗[ℂ] B →+ CStarTensorProduct N).comp (TensorProduct.mk ℂ A B a).toAddMonoidHom
  exact AddMonoidHomClass.continuous_of_bound g ‖a‖ fun b ↦ by simpa [g] using hN a b

/-- Let `N (a ⊗ b) ≤ ‖a‖ ‖b‖`. A continuous linear map `κ` out of `CStarTensorProduct N` takes
values in a closed submodule `R` as soon as `κ (a ⊗ b) ∈ R` for all `a ∈ s` and `b ∈ t`, where
the spans of `s` and `t` are dense in `A` and `B`. -/
theorem apply_mem_of_forall_tmul_mem (hN : ∀ a b, N (a ⊗ₜ b) ≤ ‖a‖ * ‖b‖) {Z : Type*}
    [AddCommMonoid Z] [Module ℂ Z] [TopologicalSpace Z] (κ : CStarTensorProduct N →L[ℂ] Z)
    {R : Submodule ℂ Z} (hR : IsClosed (R : Set Z)) {s : Set A} {t : Set B}
    (hs : Dense (Submodule.span ℂ s : Set A)) (ht : Dense (Submodule.span ℂ t : Set B))
    (h : ∀ a ∈ s, ∀ b ∈ t, κ (of N (a ⊗ₜ b)) ∈ R) (u : CStarTensorProduct N) : κ u ∈ R := by
  let ι : A ⊗[ℂ] B →ₗ[ℂ] Z :=
    (κ : CStarTensorProduct N →ₗ[ℂ] Z) ∘ₗ (of N : A ⊗[ℂ] B →ₗ[ℂ] CStarTensorProduct N)
  have htmul (a : A) (b : B) : ι (a ⊗ₜ b) ∈ R :=
    (κ.continuous.comp (continuous_of_tmul_right hN a)).apply_mem_of_mem_topologicalClosure_span
      (f := ι ∘ₗ TensorProduct.mk ℂ A B a) hR (fun b hb ↦
        (κ.continuous.comp (continuous_of_tmul_left hN b)).apply_mem_of_mem_topologicalClosure_span
          (f := ι ∘ₗ (TensorProduct.mk ℂ A B).flip b) hR (fun a ha ↦ h a ha b hb)
          (by rw [Submodule.dense_iff_topologicalClosure_eq_top.1 hs]; exact Submodule.mem_top))
      (by rw [Submodule.dense_iff_topologicalClosure_eq_top.1 ht]; exact Submodule.mem_top)
  refine induction_on u (hR.preimage κ.continuous) fun w ↦ ?_
  induction w using TensorProduct.inductionOn with
  | tmul a b => exact htmul a b
  | add w w' hw hw' => simpa using R.add_mem hw hw'

section Threefold

variable {C : Type*} [NonUnitalCStarAlgebra C]

/-- Let `N₂` be a C*-norm on `CStarTensorProduct N ⊗[ℂ] C` with `N₂ (u ⊗ c) ≤ ‖u‖ ‖c‖`.
Continuous linear maps out of `CStarTensorProduct N₂` into a Hausdorff space are determined by
their values on `(a ⊗ b) ⊗ c`. -/
theorem continuousLinearMap_ext_threefold {N₂ : CStarTensorNorm (CStarTensorProduct N) C}
    (hN₂ : ∀ u c, N₂ (u ⊗ₜ c) ≤ ‖u‖ * ‖c‖) {E : Type*} [TopologicalSpace E] [T2Space E]
    [AddCommMonoid E] [Module ℂ E] {f g : CStarTensorProduct N₂ →L[ℂ] E}
    (h : ∀ a b c, f (of N₂ (of N (a ⊗ₜ b) ⊗ₜ c)) = g (of N₂ (of N (a ⊗ₜ b) ⊗ₜ c))) :
    f = g := by
  refine continuousLinearMap_ext fun u c ↦ induction_on u
    (isClosed_eq ((map_continuous f).comp (continuous_of_tmul_left hN₂ c))
      ((map_continuous g).comp (continuous_of_tmul_left hN₂ c))) fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact h a b c
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]

/-- Let `N₂` be a C*-norm on `A ⊗[ℂ] CStarTensorProduct N` with `N₂ (a ⊗ v) ≤ ‖a‖ ‖v‖`, for a
C*-norm `N` on `B ⊗[ℂ] C`. Continuous linear maps out of `CStarTensorProduct N₂` into a Hausdorff
space are determined by their values on `a ⊗ (b ⊗ c)`. -/
theorem continuousLinearMap_ext_threefold' {N : CStarTensorNorm B C}
    {N₂ : CStarTensorNorm A (CStarTensorProduct N)} (hN₂ : ∀ a v, N₂ (a ⊗ₜ v) ≤ ‖a‖ * ‖v‖)
    {E : Type*} [TopologicalSpace E] [T2Space E] [AddCommMonoid E] [Module ℂ E]
    {f g : CStarTensorProduct N₂ →L[ℂ] E}
    (h : ∀ a b c, f (of N₂ (a ⊗ₜ of N (b ⊗ₜ c))) = g (of N₂ (a ⊗ₜ of N (b ⊗ₜ c)))) :
    f = g := by
  refine continuousLinearMap_ext fun a v ↦ induction_on v
    (isClosed_eq ((map_continuous f).comp (continuous_of_tmul_right hN₂ a))
      ((map_continuous g).comp (continuous_of_tmul_right hN₂ a))) fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul b c => exact h a b c
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]

/-- Let `N₂` be a C*-norm on `CStarTensorProduct N ⊗[ℂ] C` with `N₂ (u ⊗ c) ≤ ‖u‖ ‖c‖`.
Star homomorphisms out of `CStarTensorProduct N₂` into a C*-algebra are determined by their
values on `(a ⊗ b) ⊗ c`. -/
theorem starAlgHom_ext_threefold {N₂ : CStarTensorNorm (CStarTensorProduct N) C}
    (hN₂ : ∀ u c, N₂ (u ⊗ₜ c) ≤ ‖u‖ * ‖c‖) {Z : Type*} [NonUnitalCStarAlgebra Z]
    {φ ψ : CStarTensorProduct N₂ →⋆ₙₐ[ℂ] Z}
    (h : ∀ a b c, φ (of N₂ (of N (a ⊗ₜ b) ⊗ₜ c)) = ψ (of N₂ (of N (a ⊗ₜ b) ⊗ₜ c))) :
    φ = ψ :=
  NonUnitalStarAlgHom.ext fun u ↦ DFunLike.congr_fun (continuousLinearMap_ext_threefold hN₂
    (f := (⟨φ, map_continuous φ⟩ : CStarTensorProduct N₂ →L[ℂ] Z))
    (g := (⟨ψ, map_continuous ψ⟩ : CStarTensorProduct N₂ →L[ℂ] Z)) h) u

/-- Let `N₂` be a C*-norm on `A ⊗[ℂ] CStarTensorProduct N` with `N₂ (a ⊗ v) ≤ ‖a‖ ‖v‖`, for a
C*-norm `N` on `B ⊗[ℂ] C`. Star homomorphisms out of `CStarTensorProduct N₂` into a C*-algebra
are determined by their values on `a ⊗ (b ⊗ c)`. -/
theorem starAlgHom_ext_threefold' {N : CStarTensorNorm B C}
    {N₂ : CStarTensorNorm A (CStarTensorProduct N)} (hN₂ : ∀ a v, N₂ (a ⊗ₜ v) ≤ ‖a‖ * ‖v‖)
    {Z : Type*} [NonUnitalCStarAlgebra Z] {φ ψ : CStarTensorProduct N₂ →⋆ₙₐ[ℂ] Z}
    (h : ∀ a b c, φ (of N₂ (a ⊗ₜ of N (b ⊗ₜ c))) = ψ (of N₂ (a ⊗ₜ of N (b ⊗ₜ c)))) :
    φ = ψ :=
  NonUnitalStarAlgHom.ext fun u ↦ DFunLike.congr_fun (continuousLinearMap_ext_threefold' hN₂
    (f := (⟨φ, map_continuous φ⟩ : CStarTensorProduct N₂ →L[ℂ] Z))
    (g := (⟨ψ, map_continuous ψ⟩ : CStarTensorProduct N₂ →L[ℂ] Z)) h) u

end Threefold

end CrossNorm

/-- A star homomorphism `A ⊗[ℂ] B → C` into a C*-algebra that is bounded by `N` extends to
`CStarTensorProduct N`. -/
def extend {C : Type*} [NonUnitalCStarAlgebra C] (f : A ⊗[ℂ] B →⋆ₙₐ[ℂ] C)
    (hf : ∀ x, ‖f x‖ ≤ N x) : CStarTensorProduct N →⋆ₙₐ[ℂ] C :=
  (f.comp (equiv N).symm.toNonUnitalStarAlgHom).fromCompletion <|
    AddMonoidHomClass.continuous_of_bound _ 1 fun x ↦ by
      simpa [norm_def] using hf ((equiv N).symm x)

/-- On `A ⊗[ℂ] B`, the extension of `f` is `f`. -/
@[simp]
theorem extend_of {C : Type*} [NonUnitalCStarAlgebra C] (f : A ⊗[ℂ] B →⋆ₙₐ[ℂ] C)
    (hf : ∀ x, ‖f x‖ ≤ N x) (x : A ⊗[ℂ] B) : extend f hf (of N x) = f x := by
  rw [← coe_equiv_eq_of]
  -- `extend f hf` is by definition the extension from the completion of `CStarTensorAlgebra N`.
  exact (NonUnitalStarAlgHom.fromCompletion_apply_coe _ _ (equiv N x)).trans (by simp)

/-- If `f` preserves `N`, its extension to `CStarTensorProduct N` is isometric. -/
theorem norm_extend {C : Type*} [NonUnitalCStarAlgebra C] (f : A ⊗[ℂ] B →⋆ₙₐ[ℂ] C)
    (hf : ∀ x, ‖f x‖ = N x) (u : CStarTensorProduct N) :
    ‖extend f (fun x ↦ (hf x).le) u‖ = ‖u‖ :=
  induction_on u (isClosed_eq (continuous_norm.comp (map_continuous _)) continuous_norm)
    fun x ↦ by rw [extend_of, norm_of, hf]

/-- If `f` preserves `N`, its extension to `CStarTensorProduct N` is injective. -/
theorem extend_injective {C : Type*} [NonUnitalCStarAlgebra C] (f : A ⊗[ℂ] B →⋆ₙₐ[ℂ] C)
    (hf : ∀ x, ‖f x‖ = N x) : Function.Injective (extend f fun x ↦ (hf x).le) :=
  (AddMonoidHomClass.isometry_of_norm _ (norm_extend f hf)).injective

/-- If `f` has dense range, its extension to `CStarTensorProduct N` is surjective. -/
theorem extend_surjective {C : Type*} [NonUnitalCStarAlgebra C] (f : A ⊗[ℂ] B →⋆ₙₐ[ℂ] C)
    (hf : ∀ x, ‖f x‖ ≤ N x) (hd : DenseRange f) : Function.Surjective (extend f hf) :=
  NonUnitalStarAlgHom.surjective_of_denseRange <| hd.mono <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨of N x, extend_of f hf x⟩

section Comm

variable {N' : CStarTensorNorm B A}

/-- The flip `a ⊗ b ↦ b ⊗ a` as a star homomorphism `CStarTensorProduct N → CStarTensorProduct N'`,
for C*-norms `N` on `A ⊗[ℂ] B` and `N'` on `B ⊗[ℂ] A` that agree under the flip: the extension of
the flip of `A ⊗[ℂ] B`, which is isometric for these norms. -/
def commHom (h : ∀ x, N' (TensorProduct.comm ℂ A B x) = N x) :
    CStarTensorProduct N →⋆ₙₐ[ℂ] CStarTensorProduct N' :=
  extend ((of N').comp (Algebra.TensorProduct.commNonUnitalStarAlgHom ℂ A B)) fun x ↦ by
    simp [Algebra.TensorProduct.coe_commNonUnitalStarAlgHom, h]

/-- On `A ⊗[ℂ] B`, the flip is the algebraic flip. -/
@[simp]
theorem commHom_of (h : ∀ x, N' (TensorProduct.comm ℂ A B x) = N x) (x : A ⊗[ℂ] B) :
    commHom h (of N x) = of N' (TensorProduct.comm ℂ A B x) :=
  (extend_of _ _ x).trans (by simp [Algebra.TensorProduct.coe_commNonUnitalStarAlgHom])

/-- Flipping twice is the identity, as a composite of star homomorphisms. -/
@[simp]
theorem commHom_comp_commHom (h : ∀ x, N' (TensorProduct.comm ℂ A B x) = N x)
    (h' : ∀ y, N (TensorProduct.comm ℂ B A y) = N' y) :
    (commHom h').comp (commHom h) = NonUnitalStarAlgHom.id ℂ _ :=
  starAlgHom_ext fun a b ↦ by simp

/-- Flipping twice is the identity. -/
@[simp]
theorem commHom_commHom (h : ∀ x, N' (TensorProduct.comm ℂ A B x) = N x)
    (h' : ∀ y, N (TensorProduct.comm ℂ B A y) = N' y) (x : CStarTensorProduct N) :
    commHom h' (commHom h x) = x :=
  DFunLike.congr_fun (commHom_comp_commHom h h') x

/-- The flip is isometric. -/
@[simp]
theorem norm_commHom (h : ∀ x, N' (TensorProduct.comm ℂ A B x) = N x) (x : CStarTensorProduct N) :
    ‖commHom h x‖ = ‖x‖ :=
  norm_extend _ (fun x ↦ by simp [Algebra.TensorProduct.coe_commNonUnitalStarAlgHom, h]) x

/-- **The flip of a C*-tensor product**: for C*-norms `N` on `A ⊗[ℂ] B` and `N'` on `B ⊗[ℂ] A`
that agree under the flip, the star isomorphism `CStarTensorProduct N ≃ CStarTensorProduct N'`
sending `a ⊗ b` to `b ⊗ a` (`TauCeti.CStarTensorProduct.comm_of_tmul`). -/
def comm (h : ∀ x, N' (TensorProduct.comm ℂ A B x) = N x) :
    CStarTensorProduct N ≃⋆ₐ[ℂ] CStarTensorProduct N' :=
  .ofNonUnitalStarAlgHom (commHom h) (commHom (CStarTensorNorm.apply_comm_of_apply_comm h))
    (commHom_comp_commHom _ _) (commHom_comp_commHom _ _)

/-- The flip is the star homomorphism `TauCeti.CStarTensorProduct.commHom`. -/
@[simp]
theorem comm_apply (h : ∀ x, N' (TensorProduct.comm ℂ A B x) = N x) (x : CStarTensorProduct N) :
    comm h x = commHom h x :=
  (rfl)

/-- The inverse of the flip is the flip. -/
@[simp]
theorem comm_symm (h : ∀ x, N' (TensorProduct.comm ℂ A B x) = N x) :
    (comm h).symm = comm (CStarTensorNorm.apply_comm_of_apply_comm h) :=
  StarAlgEquiv.symm_ofNonUnitalStarAlgHom _ _ _ _

/-- The flip sends `a ⊗ b` to `b ⊗ a`. -/
theorem comm_of_tmul (h : ∀ x, N' (TensorProduct.comm ℂ A B x) = N x) (a : A) (b : B) :
    comm h (of N (a ⊗ₜ b)) = of N' (b ⊗ₜ a) := by
  simp

end Comm

section ExtendLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

variable (N) in
/-- The extension of a linear map `f : A ⊗[ℂ] B → E` into a Banach space to a continuous linear
map `CStarTensorProduct N → E`. If `‖f x‖ ≤ c * N x` for all `x`, it extends `f`
(`TauCeti.CStarTensorProduct.extendLinear_of`) and has norm at most `c`
(`TauCeti.CStarTensorProduct.norm_extendLinear_le`). -/
def extendLinear (f : A ⊗[ℂ] B →ₗ[ℂ] E) : CStarTensorProduct N →L[ℂ] E :=
  f.extendOfNorm (of N : A ⊗[ℂ] B →ₗ[ℂ] CStarTensorProduct N)

/-- On `A ⊗[ℂ] B`, the extension of a bounded linear map `f` is `f`. -/
theorem extendLinear_of {f : A ⊗[ℂ] B →ₗ[ℂ] E} {c : ℝ} (hf : ∀ x, ‖f x‖ ≤ c * N x)
    (x : A ⊗[ℂ] B) : extendLinear N f (of N x) = f x :=
  LinearMap.extendOfNorm_eq denseRange_of ⟨c, fun x ↦ by simpa using hf x⟩ x

/-- If `‖f x‖ ≤ c * N x` for all `x`, the extension of `f` has norm at most `c`. -/
theorem norm_extendLinear_le {f : A ⊗[ℂ] B →ₗ[ℂ] E} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x, ‖f x‖ ≤ c * N x) : ‖extendLinear N f‖ ≤ c :=
  LinearMap.opNorm_extendOfNorm_le denseRange_of hc fun x ↦ by simpa using hf x

end ExtendLinear

section Opposite

open MulOpposite
variable (N)

/-- The canonical dense inclusion of opposite algebras for any C⋆-tensor norm. -/
def opInclusion : (CStarTensorAlgebra N)ᵐᵒᵖ →⋆ₙₐ[ℂ] (CStarTensorProduct N)ᵐᵒᵖ :=
  NonUnitalStarAlgHom.op (Completion.coeNonUnitalStarAlgHom ℂ)

/-- On tensors the opposite inclusion is the opposite of the completion map. -/
@[simp] theorem opInclusion_op_equiv (u : A ⊗[ℂ] B) :
    opInclusion N (op (CStarTensorAlgebra.equiv N u)) = op (of N u) := by
  exact (NonUnitalStarAlgHom.op_apply_apply
    (Completion.coeNonUnitalStarAlgHom ℂ) (op (CStarTensorAlgebra.equiv N u))).trans
      (congrArg op (by rw [unop_op, Completion.coe_coeNonUnitalStarAlgHom, coe_equiv_eq_of]))

/-- Evaluation of the inclusion on an arbitrary opposite element. -/
theorem opInclusion_apply (u : (CStarTensorAlgebra N)ᵐᵒᵖ) :
    opInclusion N u = op (of N ((CStarTensorAlgebra.equiv N).symm (unop u))) := by
  rw [← opInclusion_op_equiv, StarAlgEquiv.apply_symm_apply, op_unop]

/-- The opposite inclusion has dense range. -/
theorem denseRange_opInclusion : DenseRange (opInclusion N) := by
  have h : DenseRange (Completion.coeNonUnitalStarAlgHom ℂ :
      CStarTensorAlgebra N →⋆ₙₐ[ℂ] Completion _) := by
    rw [Completion.coe_coeNonUnitalStarAlgHom]
    exact Completion.denseRange_coe
  exact (NonUnitalStarAlgHom.denseRange_op _).mpr h

end Opposite

end CStarTensorProduct

end TauCeti
