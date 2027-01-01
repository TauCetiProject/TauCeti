/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import TauCeti.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# The image of scalar extension on products

For an infinite product, the coordinates of a tuple in the image of
`TensorProduct.piScalarRightHom` must all lie in a *single* finitely generated submodule.
This condition is also sufficient. Over a field it characterizes the functions on a product `X × Y`
that come from the tensor product of a space of functions on `X` and one on `Y`. Over a Noetherian
base it gives an integrality test for a sequence of powers, hence an obstruction to surjectivity
for transcendental extensions.
-/

public section

open TensorProduct

namespace TauCeti

/-- A tuple comes from tensoring with a product of copies of the base semiring precisely
when all its coordinates lie in a common finitely generated submodule. -/
theorem mem_range_piScalarRightHom_iff {R S N ι : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
    {f : ι → N} :
    f ∈ LinearMap.range (piScalarRightHom R S N ι) ↔
      ∃ P : Submodule R N, P.FG ∧ ∀ i, f i ∈ P := by
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨P, hP, ht⟩ := exists_fg_forall_comm_lTensor_mem R t
    refine ⟨_, hP.map (TensorProduct.lid R N).toLinearMap, fun i ↦ ?_⟩
    let π : (ι → R) →ₗ[R] R := LinearMap.proj i
    have heval : (TensorProduct.lid R N).toLinearMap ∘ₗ
        (TensorProduct.comm R N R).toLinearMap ∘ₗ π.lTensor N =
        (LinearMap.proj i) ∘ₗ (piScalarRightHom R S N ι).restrictScalars R := by
      apply TensorProduct.ext'
      intro x g
      simp [π]
    exact ⟨_, ht π, LinearMap.congr_fun heval t⟩
  · rintro ⟨P, hP, hf⟩
    obtain ⟨n, x, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hP
    simp_rw [Submodule.mem_span_range_iff_exists_fun] at hf
    choose c hc using hf
    refine ⟨∑ j, x j ⊗ₜ[R] (fun i ↦ c i j), ?_⟩
    ext i
    simpa only [map_sum, piScalarRightHom_tmul, Finset.sum_apply] using hc i

/-- All powers of an integral element can be assembled into one tensor, even over
a non-Noetherian base. -/
theorem _root_.IsIntegral.pow_mem_range_piScalarRightHom {R S A : Type*} [CommRing R]
    [CommSemiring S] [Algebra R S] [Ring A] [Algebra R A] [Module S A] [IsScalarTower R S A]
    {x : A} (hx : IsIntegral R x) :
    (fun n : ℕ ↦ x ^ n) ∈ LinearMap.range (piScalarRightHom R S A ℕ) :=
  mem_range_piScalarRightHom_iff.mpr ⟨_, hx.fg_adjoin_singleton,
    fun n ↦ (Algebra.adjoin R {x}).pow_mem (Algebra.self_mem_adjoin_singleton R x) n⟩

/-- Over a Noetherian ring, the sequence of powers comes from a tensor precisely when
the element is integral. -/
@[simp high]
theorem pow_mem_range_piScalarRightHom_iff {R S A : Type*} [CommRing R] [IsNoetherianRing R]
    [CommSemiring S] [Algebra R S] [Ring A] [Algebra R A] [Module S A] [IsScalarTower R S A]
    {x : A} :
    (fun n : ℕ ↦ x ^ n) ∈ LinearMap.range (piScalarRightHom R S A ℕ) ↔ IsIntegral R x := by
  refine ⟨fun h ↦ ?_, IsIntegral.pow_mem_range_piScalarRightHom⟩
  obtain ⟨P, hP, hx⟩ := mem_range_piScalarRightHom_iff.mp h
  refine IsIntegral.of_mem_of_fg (Algebra.adjoin R {x}) (hP.of_le ?_) x
    (Algebra.self_mem_adjoin_singleton R x)
  rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submodule.span_le]
  rintro _ ⟨n, rfl⟩
  exact hx n

/-- If even one sequence fails to lift, scalar extension on products is surjective
exactly for finite products. -/
theorem piScalarRightHom_surjective_iff_finite_of_notMem_range
    {R S N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
    {f : ℕ → N} (hf : f ∉ LinearMap.range (piScalarRightHom R S N ℕ)) (ι : Type*) :
    Function.Surjective (piScalarRightHom R S N ι) ↔ Finite ι := by
  classical
  constructor
  · intro h
    by_contra! hi
    let e := Infinite.natEmbedding ι
    obtain ⟨P, hP, hg⟩ := mem_range_piScalarRightHom_iff.mp
      (LinearMap.mem_range.mpr (h (Function.extend e f 0)))
    apply hf
    refine mem_range_piScalarRightHom_iff.mpr ⟨P, hP, fun n ↦ ?_⟩
    simpa only [e.injective.extend_apply] using hg (e n)
  · intro h
    let := Fintype.ofFinite ι
    simpa only [Function.Surjective, piScalarRight_apply] using
      (piScalarRight R S N ι).surjective

/-! ### Tensor products of spaces of functions

Let `V` and `W` be modules with linear maps to the functions on `X` and on `Y`, for instance spaces
of functions. Multiplying values gives a linear map from `V ⊗ W` to the functions on `X × Y`. -/

section Functions

/-- The function on `X × Y` attached to a tensor, computed by first tensoring `W → (Y → R)`. -/
private theorem apply_eq_piScalarRightHom {R V W X Y : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] [AddCommMonoid W] [Module R W] {i : V →ₗ[R] X → R} {j : W →ₗ[R] Y → R}
    {T : V ⊗[R] W →ₗ[R] X → Y → R} (hT : ∀ v w x y, T (v ⊗ₜ w) x y = i v x * j w y)
    (t : V ⊗[R] W) (x : X) (y : Y) :
    T t x y = i (piScalarRightHom R R V Y (j.lTensor V t) y) x := by
  induction t using TensorProduct.inductionOn with
  | tmul v w => simp [hT, mul_comm]
  | add s t hs ht => simp only [map_add, Pi.add_apply, hs, ht]

/-- **The tensor product of two spaces of functions is a space of functions on the product.** If `V`
and `W` inject into the functions on `X` and on `Y` and `V` is projective, for instance if the base
semiring is a field, then the map `v ⊗ w ↦ ((x, y) ↦ v x * w y)` is injective on `V ⊗ W`. -/
theorem injective_of_forall_tmul_apply_eq_mul {R V W X Y : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [Module.Projective R V] [AddCommMonoid W] [Module R W]
    {i : V →ₗ[R] X → R} {j : W →ₗ[R] Y → R} (hi : Function.Injective i) (hj : Function.Injective j)
    {T : V ⊗[R] W →ₗ[R] X → Y → R} (hT : ∀ v w x y, T (v ⊗ₜ w) x y = i v x * j w y) :
    Function.Injective T := fun s t h ↦
  Module.Flat.lTensor_preserves_injective_linearMap j hj <| piScalarRightHom_injective R <|
    funext fun y ↦ hi <| funext fun x ↦ by
      rw [← apply_eq_piScalarRightHom hT, ← apply_eq_piScalarRightHom hT, h]

/-- The sufficiency part of `mem_range_iff_of_forall_tmul_apply_eq_mul` for a space `V` that embeds
into the functions on `X`. -/
private theorem mem_range_of_forall_tmul_apply_eq_mul {k V W X Y : Type*} [Field k]
    [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W] {i : V →ₗ[k] X → k}
    {j : W →ₗ[k] Y → k} (hi : Function.Injective i) {T : V ⊗[k] W →ₗ[k] X → Y → k}
    (hT : ∀ v w x y, T (v ⊗ₜ w) x y = i v x * j w y) {F : X → Y → k}
    (hfin : FiniteDimensional k (Submodule.span k (Set.range fun y x ↦ F x y)))
    (hV : ∀ y, (fun x ↦ F x y) ∈ LinearMap.range i) (hW : ∀ x, F x ∈ LinearMap.range j) :
    F ∈ LinearMap.range T := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  choose G hG using hV
  -- The slices, as elements of `V`, span a finite-dimensional space, so they are the
  -- coordinates of a tensor `t ∈ V ⊗ (Y → k)`.
  have hspan : (Submodule.span k (Set.range G)).FG := by
    refine Submodule.fg_of_fg_map_injective i hi ?_
    rw [Submodule.map_span, ← Set.range_comp, show i ∘ G = fun y x ↦ F x y from funext hG]
    exact Module.Finite.iff_fg.1 hfin
  obtain ⟨t, ht⟩ := mem_range_piScalarRightHom_iff (R := k) (S := k).2
    ⟨_, hspan, fun y ↦ Submodule.subset_span (Set.mem_range_self y)⟩
  -- The evaluations at the points of `X` separate the points of `V`, and contracting `t`
  -- with them gives the slices `F x`. So `t` comes from `V ⊗ W`.
  have hcomp (x : X) (s : V ⊗[k] (Y → k)) :
      LinearMap.tensorComponent (LinearMap.proj x ∘ₗ i) (TensorProduct.comm k V (Y → k) s) =
        fun y ↦ i (piScalarRightHom k k V Y s y) x := by
    induction s using TensorProduct.inductionOn with
    | tmul v f => ext y; simp [mul_comm]
    | add s s' hs hs' => rw [map_add, map_add, hs, hs']; ext y; simp
  have hmem : TensorProduct.comm k V (Y → k) t ∈
      LinearMap.range (TensorProduct.map (LinearMap.range j).subtype
        (LinearMap.id : V →ₗ[k] V)) := by
    refine (Submodule.tensor_mem_range_iff_forall_tensorComponent_mem_of_forall_apply_eq_zero _
      (fun x ↦ LinearMap.proj x ∘ₗ i)
      (fun v hv ↦ (map_eq_zero_iff i hi).1 (funext hv)) _).2 fun x ↦ ?_
    rw [hcomp, ht]
    simpa only [fun y ↦ congrFun (hG y) x] using hW x
  obtain ⟨u, hu⟩ := hmem
  obtain ⟨s, rfl⟩ := LinearMap.rTensor_surjective V j.surjective_rangeRestrict u
  refine ⟨(TensorProduct.comm k V W).symm s, funext fun x ↦ funext fun y ↦ ?_⟩
  have hs : j.lTensor V ((TensorProduct.comm k V W).symm s) = t :=
    (TensorProduct.comm k V (Y → k)).injective <| by
      rw [← LinearMap.rTensor_comm, LinearEquiv.apply_symm_apply, ← hu, ← LinearMap.rTensor_def,
        ← LinearMap.rTensor_comp_apply, LinearMap.subtype_comp_rangeRestrict]
  rw [apply_eq_piScalarRightHom hT, hs, ht]
  exact congrFun (hG y) x

/-- **The functions on a product coming from a tensor product of spaces of functions.** Let `V` and
`W` be spaces of functions on `X` and on `Y` over a field. A function `F` on `X × Y` is a finite sum
of products `v x * w y` with `v ∈ V` and `w ∈ W` exactly when its slices `F (·, y)` lie in `V` and
span a finite-dimensional space, and its slices `F (x, ·)` lie in `W`. -/
theorem mem_range_iff_of_forall_tmul_apply_eq_mul {k V W X Y : Type*} [Field k] [AddCommMonoid V]
    [Module k V] [AddCommMonoid W] [Module k W] {i : V →ₗ[k] X → k} {j : W →ₗ[k] Y → k}
    {T : V ⊗[k] W →ₗ[k] X → Y → k}
    (hT : ∀ v w x y, T (v ⊗ₜ w) x y = i v x * j w y) {F : X → Y → k} :
    F ∈ LinearMap.range T ↔
      FiniteDimensional k (Submodule.span k (Set.range fun y x ↦ F x y)) ∧
        (∀ y, (fun x ↦ F x y) ∈ LinearMap.range i) ∧ ∀ x, F x ∈ LinearMap.range j := by
  constructor
  · rintro ⟨t, rfl⟩
    have hy (y : Y) : (fun x ↦ T t x y) = i (piScalarRightHom k k V Y (j.lTensor V t) y) :=
      funext fun x ↦ apply_eq_piScalarRightHom hT t x y
    refine ⟨?_, fun y ↦ ⟨_, (hy y).symm⟩, fun x ↦ ?_⟩
    · obtain ⟨P, hP, hmem⟩ := mem_range_piScalarRightHom_iff.1
        (LinearMap.mem_range_self (piScalarRightHom k k V Y) (j.lTensor V t))
      have : FiniteDimensional k (P.map i) := .of_fg (hP.map i)
      refine Submodule.finiteDimensional_of_le (S₂ := P.map i) (Submodule.span_le.2 ?_)
      rintro _ ⟨y, rfl⟩
      exact ⟨_, hmem y, (hy y).symm⟩
    · induction t using TensorProduct.inductionOn with
      | tmul v w => exact ⟨i v x • w, funext fun y ↦ by simp [hT]⟩
      | add s t hs ht =>
        rw [map_add, Pi.add_apply]
        exact add_mem (hs fun y ↦ funext fun x ↦ apply_eq_piScalarRightHom hT s x y)
          (ht fun y ↦ funext fun x ↦ apply_eq_piScalarRightHom hT t x y)
  · rintro ⟨hfin, hV, hW⟩
    -- Replace `V` by its image, using a linear section of `V → range i`.
    obtain ⟨l, hl⟩ := Module.projective_lifting_property i.rangeRestrict LinearMap.id
      i.surjective_rangeRestrict
    have hl' (v : LinearMap.range i) : i (l v) = v :=
      congrArg Subtype.val (LinearMap.congr_fun hl v)
    obtain ⟨t, ht⟩ := mem_range_of_forall_tmul_apply_eq_mul (Submodule.injective_subtype _)
      (i := (LinearMap.range i).subtype) (T := T ∘ₗ l.rTensor W)
      (fun v w x y ↦ by simp [hT, hl']) hfin (by simpa using hV) hW
    exact ⟨_, ht⟩

end Functions

end TauCeti
