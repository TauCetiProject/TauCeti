/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Colon
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.Span.ScalarTower
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Scalar extension of images, products and powers of submodules

For submodules of modules over a commutative algebra, `Submodule.tensorProductMap` compares
their tensor product over the base ring with the ambient tensor product over the algebra.
Its range is the bilinear image, using Mathlib's `TensorProduct.mapOfCompatibleSMul`,
`TensorProduct.mapIncl`, and `TensorProduct.map₂_eq_range_lift_comp_mapIncl`.

Extension of scalars commutes with taking images of submodules under linear maps, and preserves
products and powers of submodules of an algebra (`Submodule.baseChange_mul`,
`Submodule.baseChange_pow`). The latter applies, in particular, to the homogeneous pieces of
tensor and exterior algebras, defined as powers of their generators. It carries the translate
`b p` by a unit `b` to the translate by `1 ⊗ b` (`Submodule.baseChange_units_smul`). It also
commutes with multiplication of a submodule by an ideal, extended to the algebra
(`Submodule.baseChange_smul`), so it carries `I ^ i • M` to `(I A) ^ i • (A ⊗[R] M)`
(`Submodule.baseChange_pow_smul_top`).
When `A ⊗[R] p → A ⊗[R] M` is injective, `A ⊗[R] p` is isomorphic to the base change
`p.baseChange A` (`Submodule.baseChangeEquivOfInjective`).

For submodules `p` and `q`, every element of `(p ⊔ q) ⊗[R] M` is the sum of images of elements of
`p ⊗[R] M` and `q ⊗[R] M` under the maps induced by the inclusions
(`Submodule.exists_eq_rTensor_inclusion_add`). Equivalences of the factors that preserve the
underlying vectors do not change the inclusion of `p ⊗[R] q` (`TensorProduct.mapIncl_congr`). For
an ideal `I` and a submodule `J`, the image of `M ⊗[R] (I • J)` in `M ⊗[R] J` is
`I • (M ⊗[R] J)` (`LinearMap.range_lTensor_inclusion_smul`), and likewise on the right
(`LinearMap.range_rTensor_inclusion_smul`).

The product of tensor products of submodules is the tensor product of their products
(`Submodule.map₂_mk_mul_map₂_mk`). Linear maps `f : A →ₗ[R] B` of scalar factors and
`g : M →ₗ[R] N` carry `p.baseChange A` into `(p.map g).baseChange B` under `f ⊗ g`
(`Submodule.map_mem_baseChange`), a linear form on `A` carries `p.baseChange A` into `p`
(`Submodule.lid_rTensor_mem_of_mem_baseChange`), and for an algebra map
`f : A →ₐ[R] B` the `B`-span of the image of `span A s` under `f ⊗ id` equals the `B`-span of the
image of `s` (`Submodule.span_rTensor_image_span`). In particular, if a family `X` spans `M` over
`R`, then the tensors `1 ⊗ X i` span `A ⊗[R] M` over `A` (`TauCeti.span_one_tmul_eq_top`), and
consequently any `B`-linear map into `B ⊗[F] V` whose range contains every `1 ⊗ v` is surjective
(`LinearMap.surjective_of_one_tmul_mem_range`).

For a module `B` over an `R`-algebra `A`, a submodule stays embedded after tensoring with `B` over
`R` if it does so after extending scalars to `A` and then after tensoring with `B` over `A`
(`Submodule.lTensor_subtype_injective_of_baseChange`).

Tensor injectivity of a submodule descends along a surjection under a kernel condition.
Tensor-kernel elements lift through a smaller submodule if the quotient image inclusion
stays injective after tensoring.

Let `e : M ≃ₗ[R] N ⊗[R] W` be a linear equivalence with `W` flat, and let `p` and `q` be
submodules of `M` and `N` such that `e` carries `p` onto the image of `q ⊗ W` in `N ⊗ W`. Since
`W` is flat, `q ⊗ W → N ⊗ W` is injective, so `e` restricts to an identification
`p ≃ₗ[R] q ⊗[R] W` (`LinearEquiv.ofSubmodulesRTensor`), which followed by that inclusion is `e`
(`LinearEquiv.rTensor_subtype_ofSubmodulesRTensor`). This is the counterpart of Mathlib's
`LinearEquiv.ofSubmodules` when the target submodule is a tensor product.
-/

public section

open scoped TensorProduct Pointwise

namespace Submodule

/-- If the inclusion of the image of `K` in `F ⧸ P` stays injective after tensoring by `M`,
then every element of `M ⊗[R] K` killed by the inclusion into `F` comes from `M ⊗[R] (K ⊓ P)`.
The lifted element is also killed by the inclusion into `F`. -/
theorem exists_lTensor_inclusion_inf_preimage_of_eq_zero {R F M : Type*} [CommRing R]
    [AddCommGroup F] [Module R F] [AddCommGroup M] [Module R M]
    (K : Submodule R F) {P : Submodule R F}
    (hinj : Function.Injective ((K.map P.mkQ).subtype.lTensor M))
    (z : M ⊗[R] K) (hz : K.subtype.lTensor M z = 0) :
    ∃ w : M ⊗[R] ↥(K ⊓ P),
      (Submodule.inclusion (inf_le_left : K ⊓ P ≤ K)).lTensor M w = z ∧
        (K ⊓ P).subtype.lTensor M w = 0 := by
  obtain ⟨q, hq, hex, hcomm⟩ := K.exists_exact_codRestrict_mkQ P
    (f := Submodule.inclusion (inf_le_left : K ⊓ P ≤ K)) fun x ↦ by
      simp [Submodule.range_inclusion]
  have hzero : q.lTensor M z = 0 := by
    apply hinj
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hcomm,
      LinearMap.lTensor_comp, LinearMap.comp_apply, hz, map_zero]
  obtain ⟨w, rfl⟩ := ((_root_.lTensor_exact M hex hq) z).mp hzero
  refine ⟨w, rfl, ?_⟩
  rw [← hz, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
    Submodule.subtype_comp_inclusion]

/-- A surjective linear map descends tensor injectivity of a submodule inclusion
when the restricted map kills the tensor kernel of its inverse image. -/
theorem _root_.LinearMap.lTensor_subtype_injective_of_surjective
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {F N : Type*} [AddCommGroup F] [Module R F] [AddCommGroup N] [Module R N]
    (φ : F →ₗ[R] N) (hφ : Function.Surjective φ) (L : Submodule R N)
    (hmap : ∀ z : M ⊗[R] L.comap φ, (L.comap φ).subtype.lTensor M z = 0 →
      (φ.submoduleComap L).lTensor M z = 0) :
    Function.Injective (L.subtype.lTensor M) := by
  let LF : Submodule R F := L.comap φ
  let φL := φ.submoduleComap L
  have hφL : Function.Surjective φL := φ.submoduleComap_surjective_of_surjective L hφ
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective M hφL x
  have hsq : L.subtype ∘ₗ φL = φ ∘ₗ LF.subtype :=
    LinearMap.subtype_comp_restrict (fun _ hx ↦ hx)
  have hz : φ.lTensor M (LF.subtype.lTensor M y) = 0 := by
    rw [← LinearMap.comp_apply (φ.lTensor M), ← LinearMap.lTensor_comp, ← hsq,
      LinearMap.lTensor_comp, LinearMap.comp_apply, hx]
  -- Exactness lifts the image of y into the tensor with the kernel of the surjection.
  obtain ⟨witness, hw⟩ := ((_root_.lTensor_exact (R := R)
    (M := ↥(LinearMap.ker φ)) (N := F) (P := N)
    (f := (LinearMap.ker φ).subtype) (g := φ) M
    (LinearMap.exact_subtype_ker_map φ) hφ) _).1 hz
  have hle : LinearMap.ker φ ≤ LF := LinearMap.ker_le_comap φ
  have hzero : φL ∘ₗ Submodule.inclusion hle = 0 := by
    ext x; exact congr(($(LinearMap.mem_ker.mp x.property) : N))
  have hw' : φL.lTensor M ((Submodule.inclusion hle).lTensor M witness) = 0 := by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hzero]
    simp
  -- Subtract the kernel lift before descending to the original element.
  have hdiff : LF.subtype.lTensor M (y - (Submodule.inclusion hle).lTensor M witness) = 0 := by
    rw [map_sub, sub_eq_zero, ← hw, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      Submodule.subtype_comp_inclusion]
  have := hmap _ hdiff
  rwa [map_sub, hw', sub_zero] at this


section TensorProductMap

variable {R K V W : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K]
  [AddCommMonoid V] [Module K V] [Module R V] [IsScalarTower R K V]
  [AddCommMonoid W] [Module K W] [Module R W] [IsScalarTower R K W]

/-- The canonical `R`-linear map from the tensor product of two submodules to the tensor
product of their ambient modules over a commutative `R`-algebra `K`, with scalars restricted
to `R` in the codomain. -/
def tensorProductMap (L : Submodule R V) (M : Submodule R W) :
    L ⊗[R] M →ₗ[R] V ⊗[K] W :=
  (TensorProduct.mapOfCompatibleSMul K R R V W).comp (TensorProduct.mapIncl L M)

/-- The tensor map sends a pure submodule tensor to the corresponding ambient tensor. -/
@[simp]
theorem tensorProductMap_tmul (L : Submodule R V) (M : Submodule R W) (x : L) (y : M) :
    L.tensorProductMap M (x ⊗ₜ[R] y) = (x : V) ⊗ₜ[K] (y : W) := by
  simp [tensorProductMap, TensorProduct.mapIncl]

/-- The tensor map has as image the bilinear image of the two submodules. -/
@[simp]
theorem range_tensorProductMap (L : Submodule R V) (M : Submodule R W) :
    LinearMap.range (L.tensorProductMap (K := K) M) =
      map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ R R) L M := by
  have h : TensorProduct.mapOfCompatibleSMul K R R V W =
      TensorProduct.lift ((TensorProduct.mk K V W).restrictScalars₁₂ R R) := by
    ext x y
    simp
  rw [tensorProductMap, h]
  exact (TensorProduct.map₂_eq_range_lift_comp_mapIncl _ L M).symm

end TensorProductMap

-- Extension of scalars commuting with `Submodule.map` is now Mathlib's `Submodule.baseChange_map`;
-- TauCeti keeps it a simp lemma, as its own copy was.
attribute [simp] baseChange_map

section ScalarMap

variable {R M N A B : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

/-- Linear maps `f : A →ₗ[R] B` of scalar factors and `g : M →ₗ[R] N` carry, under `f ⊗ g`, the
scalar extension of a submodule `p` along `A` into the scalar extension of `p.map g` along `B`. In
particular, a scalar extension along `A` is stable under `f ⊗ id` for every linear endomorphism `f`
of `A`. -/
theorem map_mem_baseChange (p : Submodule R M) (f : A →ₗ[R] B) (g : M →ₗ[R] N) {x : A ⊗[R] M}
    (hx : x ∈ p.baseChange A) : TensorProduct.map f g x ∈ (p.map g).baseChange B := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨TensorProduct.map f (g.submoduleMap p) y, ?_⟩
  induction y using TensorProduct.inductionOn with
  | tmul a m => simp
  | add y z hy hz => simp only [map_add, hy, hz]

/-- A linear form `f` on the scalar factor carries the scalar extension of a submodule `p` into
`p`. -/
theorem lid_rTensor_mem_of_mem_baseChange (p : Submodule R M) (f : A →ₗ[R] R) {x : A ⊗[R] M}
    (hx : x ∈ p.baseChange A) : TensorProduct.lid R M (f.rTensor M x) ∈ p := by
  have h := mem_map_of_mem (f := (TensorProduct.lid R M).toLinearMap)
    (p.map_mem_baseChange f .id hx)
  rwa [map_baseChange_self _ .id (by simp), map_id, map_id] at h

/-- For an `R`-algebra map `f : A →ₐ[R] B`, the `B`-span of the image of `span A s` under `f ⊗ id`
equals the `B`-span of the image of `s`. -/
theorem span_rTensor_image_span (f : A →ₐ[R] B) (s : Set (A ⊗[R] M)) :
    span B (f.toLinearMap.rTensor M '' (span A s : Set (A ⊗[R] M))) =
      span B (f.toLinearMap.rTensor M '' s) := by
  rw [← LinearMap.coe_baseChangeₛₗ_id, span_image_span]

end ScalarMap

section Inclusion

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The images of `p ⊗[R] M` and `q ⊗[R] M` span `(p ⊔ q) ⊗[R] M`. -/
theorem exists_eq_rTensor_inclusion_add (p q : Submodule R N) (t : ↥(p ⊔ q) ⊗[R] M) :
    ∃ a b, t = (inclusion le_sup_left).rTensor M a + (inclusion le_sup_right).rTensor M b := by
  induction t with
  | tmul x m =>
    obtain ⟨y, hy, z, hz, hyz⟩ := mem_sup.mp x.property
    refine ⟨⟨y, hy⟩ ⊗ₜ m, ⟨z, hz⟩ ⊗ₜ m, ?_⟩
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, ← TensorProduct.add_tmul]
    exact congrArg (· ⊗ₜ m) (Subtype.ext hyz.symm)
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨a₁, b₁, rfl⟩ := h₁
    obtain ⟨a₂, b₂, rfl⟩ := h₂
    exact ⟨a₁ + a₂, b₁ + b₂, by rw [map_add, map_add, add_add_add_comm]⟩

/-- The image of `M ⊗[R] (I • J)` in `M ⊗[R] J` is `I • (M ⊗[R] J)`. -/
@[simp]
theorem _root_.LinearMap.range_lTensor_inclusion_smul (I : Ideal R) (J : Submodule R N) :
    LinearMap.range ((inclusion (smul_le_right : I • J ≤ J)).lTensor M) =
      (I • ⊤ : Submodule R (M ⊗[R] J)) := by
  refine le_antisymm ?_ (smul_le.mpr ?_)
  · rintro _ ⟨u, rfl⟩
    induction u using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add]; exact add_mem hu hv
    | tmul m y =>
      -- In `J`, the element `y` of `I • J` lies in `I • ⊤`, since `I • J` is the image of `I • ⊤`.
      have hy : (y : N) ∈ (I • ⊤ : Submodule R J).map J.subtype := by
        rw [map_smul'', map_top, range_subtype]
        exact y.property
      obtain ⟨z, hz, hzy⟩ := hy
      have hz' : inclusion smul_le_right y = z := Subtype.ext hzy.symm
      rw [LinearMap.lTensor_tmul, hz']
      have := mem_map_of_mem (f := TensorProduct.mk R M J m) hz
      rw [map_smul''] at this
      exact smul_mono le_rfl le_top this
  · rintro r hr t -
    induction t using TensorProduct.inductionOn with
    | add t u ht hu => rw [smul_add]; exact add_mem ht hu
    | tmul m y =>
      -- `r • (m ⊗ y) = m ⊗ (r • y)`, and `r • y` lies in `I • J`.
      refine ⟨m ⊗ₜ ⟨r • (y : N), smul_mem_smul hr y.property⟩, ?_⟩
      rw [LinearMap.lTensor_tmul, ← TensorProduct.tmul_smul]
      exact congrArg (m ⊗ₜ[R] ·) (by ext; simp)

/-- The image of `(I • J) ⊗[R] M` in `J ⊗[R] M` is `I • (J ⊗[R] M)`. -/
@[simp]
theorem _root_.LinearMap.range_rTensor_inclusion_smul (I : Ideal R) (J : Submodule R N) :
    LinearMap.range ((inclusion (smul_le_right : I • J ≤ J)).rTensor M) =
      (I • ⊤ : Submodule R (J ⊗[R] M)) := by
  -- Transport the left-hand statement along the symmetry of the tensor product.
  rw [← LinearMap.comm_comp_lTensor_comp_comm_eq]
  simp [LinearMap.range_comp]

/-- Linear equivalences `p ≃ p'` and `q ≃ q'` of submodules that preserve the underlying vectors,
such as the transports `LinearEquiv.ofEq` along equalities of submodules, do not change the
inclusion of `p ⊗ q` into `M ⊗ N`. -/
theorem _root_.TensorProduct.mapIncl_congr {p p' : Submodule R M} {q q' : Submodule R N}
    (e₁ : p ≃ₗ[R] p') (e₂ : q ≃ₗ[R] q') (h₁ : ∀ v, (e₁ v : M) = v) (h₂ : ∀ w, (e₂ w : N) = w)
    (x : p ⊗[R] q) :
    TensorProduct.mapIncl p' q' (TensorProduct.congr e₁ e₂ x) = TensorProduct.mapIncl p q x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [h₁, h₂]
  | add x y hx hy => simp only [map_add, hx, hy]

end Inclusion

section Multiplication

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
  [Algebra R A] [Algebra R B]

/-- The product of tensor products of submodules is the tensor product of their products. -/
theorem map₂_mk_mul_map₂_mk (P S : Submodule R A) (Q T : Submodule R B) :
    map₂ (TensorProduct.mk R A B) P Q * map₂ (TensorProduct.mk R A B) S T =
      map₂ (TensorProduct.mk R A B) (P * S) (Q * T) := by
  refine le_antisymm (mul_le.mpr fun x hx y hy ↦ ?_) (map₂_le.mpr fun x hx y hy ↦ ?_)
  · rw [← TensorProduct.range_mapIncl] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    induction a with
    | tmul p q =>
      induction b with
      | tmul s t =>
        simpa using apply_mem_map₂ (TensorProduct.mk R A B)
          (mul_mem_mul p.property s.property) (mul_mem_mul q.property t.property)
      | add b c hb hc => simpa [mul_add] using Submodule.add_mem _ hb hc
    | add a c ha hc => simpa [add_mul] using Submodule.add_mem _ ha hc
  · refine Submodule.mul_induction_on hx (fun p hp s hs ↦ ?_) fun x x' hx hx' ↦ ?_
    · refine Submodule.mul_induction_on hy (fun q hq t ht ↦ ?_) fun y y' hy hy' ↦ ?_
      · simpa using mul_mem_mul (apply_mem_map₂ (TensorProduct.mk R A B) hp hq)
          (apply_mem_map₂ (TensorProduct.mk R A B) hs ht)
      · simpa [TensorProduct.tmul_add] using add_mem hy hy'
    · simpa [TensorProduct.add_tmul] using add_mem hx hx'

end Multiplication

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [Semiring B]
variable [Algebra R A] [Algebra R B]

/-- Extension of scalars preserves products of submodules of an algebra. -/
@[simp]
theorem baseChange_mul (p q : Submodule R B) :
    (p * q).baseChange A = p.baseChange A * q.baseChange A := by
  conv_lhs => rw [← p.span_eq, ← q.span_eq, span_mul_span, baseChange_span]
  rw [baseChange_eq_span, baseChange_eq_span, map_coe, map_coe, span_mul_span]
  exact congrArg (span A)
    (Set.image_mul (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B))

/-- Extension of scalars preserves powers of submodules of an algebra. -/
@[simp]
theorem baseChange_pow (p : Submodule R B) (n : ℕ) :
    (p ^ n).baseChange A = p.baseChange A ^ n := by
  conv_lhs => rw [← p.span_eq, span_pow, baseChange_span]
  rw [baseChange_eq_span, map_coe, span_pow]
  exact congrArg (span A) (Set.image_pow
    (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B) (p : Set B) n)

/-- Extension of scalars carries the translate `b p` of a submodule of an algebra by a unit `b`
to the translate of `p.baseChange A` by the unit `1 ⊗ b`. -/
theorem baseChange_units_smul (p : Submodule R B) (b : Bˣ) :
    (b • p).baseChange A =
      Units.map (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toMonoidHom b •
        p.baseChange A := by
  rw [Units.smul_def, Units.smul_def, pointwise_smul_def, baseChange_map, pointwise_smul_def]
  -- `id ⊗ (b * ·)` is left multiplication by `1 ⊗ b`.
  congr 1
  exact Algebra.baseChange_lmul (R := R) (A := A) (b : B)

section Smul

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid M]
  [Module R M]

/-- Extension of scalars commutes with multiplication by an ideal: the base change of `I • p` is
`I A • p A`, where `I A` is the extension of `I` to `A`. The algebra `A` need not be commutative;
then `I A` is a left ideal. -/
theorem baseChange_smul {A : Type*} [Semiring A] [Algebra R A] (I : Ideal R) (p : Submodule R M) :
    (I • p).baseChange A = I.map (algebraMap R A) • p.baseChange A := by
  -- A scalar `a` of `R` acts on `1 ⊗ x` as its image in `A`.
  have h (a : R) (x : M) : (1 : A) ⊗ₜ[R] (a • x) = algebraMap R A a • ((1 : A) ⊗ₜ[R] x) := by
    rw [TensorProduct.tmul_smul, algebraMap_smul]
  refine le_antisymm ?_ (smul_le.2 fun r hr y hy ↦ mem_colon.1 (?_ : r ∈ _) y hy)
  · refine baseChange_le_iff_le_comap.2 (smul_le.2 fun a ha x hx ↦ ?_)
    rw [mem_comap, restrictScalars_mem, TensorProduct.mk_apply, h]
    exact smul_mem_smul (Ideal.mem_map_of_mem _ ha) (tmul_mem_baseChange_of_mem 1 hx)
  -- Each `a ∈ I` multiplies `p A` into `(I • p) A`.
  refine (Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_) hr
  rw [Ideal.mem_comap, mem_colon]
  intro y hy
  have hle : p.baseChange A ≤ ((I • p).baseChange A).comap (a • LinearMap.id) := by
    refine baseChange_le_iff_le_comap.2 fun n hn ↦ ?_
    rw [mem_comap, restrictScalars_mem, mem_comap, TensorProduct.mk_apply, LinearMap.smul_apply,
      LinearMap.id_apply, ← TensorProduct.tmul_smul]
    exact tmul_mem_baseChange_of_mem 1 (smul_mem_smul ha hn)
  rw [algebraMap_smul]
  exact hle hy

/-- The base change of `I ^ i • M` is `(I A) ^ i • (A ⊗[R] M)`, where `I A` is the extension of
`I` to `A`. -/
theorem baseChange_pow_smul_top (I : Ideal R) (i : ℕ) :
    (I ^ i • ⊤ : Submodule R M).baseChange A = I.map (algebraMap R A) ^ i • ⊤ := by
  rw [baseChange_smul, Ideal.map_pow, baseChange_top]

end Smul

section EquivOfInjective

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid M]
  [Module R M]

/-- If `A ⊗[R] p → A ⊗[R] M` is injective, then `Submodule.toBaseChange` identifies `A ⊗[R] p`
with its image, the `A`-span `p.baseChange A` of `p` in `A ⊗[R] M`. This is the non-flat
counterpart of Mathlib's `Submodule.toBaseChange.toLinearEquiv`. -/
noncomputable def baseChangeEquivOfInjective (p : Submodule R M)
    (hp : Function.Injective (p.subtype.lTensor A)) : A ⊗[R] p ≃ₗ[A] p.baseChange A :=
  .ofBijective (p.toBaseChange A)
    ⟨(p.subtype.baseChange A).injective_rangeRestrict_iff.2
      (by rwa [LinearMap.baseChange_eq_lTensor]), p.toBaseChange_surjective A⟩

/-- `Submodule.baseChangeEquivOfInjective` is Mathlib's `Submodule.toBaseChange`. -/
@[simp]
theorem baseChangeEquivOfInjective_apply (p : Submodule R M)
    (hp : Function.Injective (p.subtype.lTensor A)) (y : A ⊗[R] p) :
    p.baseChangeEquivOfInjective hp y = p.toBaseChange A y :=
  LinearEquiv.ofBijective_apply _ y

end EquivOfInjective

section Tower

variable {R A B M M' : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid B]
  [Module R B] [Module A B] [IsScalarTower R A B] [AddCommMonoid M] [Module R M] [AddCommMonoid M']
  [Module A M']

/-- **A submodule stays embedded after tensoring in two steps**: let `B` be a module over an
`R`-algebra `A`, for instance an algebra in a tower `R → A → B`. If `A ⊗[R] N → A ⊗[R] M ≃ M'` is
injective, and tensoring the inclusion of its image with `B` over `A` is too, then
`B ⊗[R] N → B ⊗[R] M` is injective. -/
theorem lTensor_subtype_injective_of_baseChange (e : A ⊗[R] M ≃ₗ[A] M') {N : Submodule R M}
    (hN : Function.Injective (N.subtype.lTensor A))
    (hN' : Function.Injective (((N.baseChange A).map e.toLinearMap).subtype.lTensor B)) :
    Function.Injective (N.subtype.lTensor B) := by
  let u := N.baseChangeEquivOfInjective hN ≪≫ₗ e.submoduleMap (N.baseChange A)
  have hu : e.toLinearMap ∘ₗ N.subtype.baseChange A =
      ((N.baseChange A).map e.toLinearMap).subtype ∘ₗ u.toLinearMap := by
    refine LinearMap.ext_one_tmul fun x ↦ ?_
    simp [u]
  rw [← LinearMap.injective_lTensor_baseChange_iff _ A B]
  refine Function.Injective.of_comp (f := e.toLinearMap.lTensor B) ?_
  rw [← LinearMap.coe_comp, ← LinearMap.lTensor_comp, hu, LinearMap.lTensor_comp,
    LinearMap.coe_comp]
  exact hN'.comp (u.lTensor B).injective

end Tower

end Submodule

namespace TauCeti

/-- **A spanning family stays spanning after extension of scalars**: if `X` spans the
`R`-module `M`, then the tensors `1 ⊗ X i` span `A ⊗[R] M` over `A`. -/
theorem span_one_tmul_eq_top {R A M ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] {X : ι → M} (hX : Submodule.span R (Set.range X) = ⊤) :
    Submodule.span A (Set.range fun i ↦ (1 : A) ⊗ₜ[R] X i) = ⊤ := by
  have h := congrArg (Submodule.baseChange A) hX
  rwa [Submodule.baseChange_span, Submodule.baseChange_top, ← Set.range_comp] at h

end TauCeti

namespace LinearMap

/-- A `B`-linear map into `B ⊗[F] V` whose range contains every pure tensor `1 ⊗ v` is
surjective. -/
theorem surjective_of_one_tmul_mem_range {F B V M : Type*} [CommSemiring F]
    [Semiring B] [Algebra F B] [AddCommMonoid V] [Module F V] [AddCommMonoid M] [Module B M]
    (f : M →ₗ[B] B ⊗[F] V) (h : ∀ v : V, (1 : B) ⊗ₜ[F] v ∈ LinearMap.range f) :
    Function.Surjective f := by
  have htop : Submodule.span B (Set.range fun v : V ↦ (1 : B) ⊗ₜ[F] v) = ⊤ :=
    TauCeti.span_one_tmul_eq_top (R := F) (A := B) (X := (_root_.id : V → V))
      (by rw [Set.range_id, Submodule.span_univ])
  rw [← LinearMap.range_eq_top, ← top_le_iff, ← htop]
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr h)

end LinearMap

namespace LinearEquiv

variable {R M N W : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid W] [Module R W] [Module.Flat R W]

/-- **The restriction of an identification `M ≅ N ⊗ W` to submodules**: if `e` carries `p` onto
the image of `q ⊗ W` in `N ⊗ W`, for `W` flat, then `e` restricts to `p ≃ₗ[R] q ⊗[R] W`
(`LinearEquiv.rTensor_subtype_ofSubmodulesRTensor`). -/
noncomputable def ofSubmodulesRTensor (e : M ≃ₗ[R] N ⊗[R] W) (p : Submodule R M)
    (q : Submodule R N) (h : p.map e.toLinearMap = LinearMap.range (q.subtype.rTensor W)) :
    p ≃ₗ[R] q ⊗[R] W :=
  (e.ofSubmodules _ _ h).trans
    (LinearEquiv.ofInjective _ (Module.Flat.rTensor_preserves_injective_linearMap _
      q.injective_subtype)).symm

/-- The restriction `p ≃ₗ[R] q ⊗[R] W` of `e`, followed by the inclusion of `q ⊗ W` into `N ⊗ W`,
is `e`. -/
@[simp]
theorem rTensor_subtype_ofSubmodulesRTensor (e : M ≃ₗ[R] N ⊗[R] W) (p : Submodule R M)
    (q : Submodule R N) (h : p.map e.toLinearMap = LinearMap.range (q.subtype.rTensor W))
    (v : p) :
    q.subtype.rTensor W (e.ofSubmodulesRTensor p q h v) = e v := by
  rw [ofSubmodulesRTensor, LinearEquiv.trans_apply,
    ← LinearEquiv.ofInjective_apply (h := Module.Flat.rTensor_preserves_injective_linearMap _
      q.injective_subtype), LinearEquiv.apply_symm_apply, LinearEquiv.ofSubmodules_apply]

end LinearEquiv
