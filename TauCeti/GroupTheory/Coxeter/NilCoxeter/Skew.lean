/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import TauCeti.GroupTheory.Coxeter.Length
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# NilCoxeter algebras with moving coefficients

For a Coxeter group acting on a commutative algebra `A`, the skew nilCoxeter algebra has
an `A`-basis `T_w` and multiplication
`(a T_u)(b T_v) = a u(b) T_(uv)` when lengths add, and zero otherwise.
In particular, its coefficient ring is generally not central. This is the algebraic model
for the crossing filtration of quiver Hecke algebras: permutations move both polynomial
variables and colour idempotents.

The construction uses regular operators: evaluation at the identity basis vector recovers the
coefficients and proves freeness without restrictions on characteristic or zero divisors.
The ordinary nilCoxeter algebra specializes this construction to the trivial action.
Unlike a skew group algebra, a product is zero whenever Coxeter lengths fail to add.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2–3.2.3, for the
  polynomial–nilCoxeter algebra in the PBW theorem.
* N. Iwahori, *On the structure of a Hecke ring of a Chevalley group over a finite field*,
  J. Fac. Sci. Univ. Tokyo Sect. I 10 (1964), 215–236. Evaluation at `single 1 1` follows
  the independence and coordinate arguments in `CoxeterMatrix.HeckeAlgebra.linearIndependent_Tw`
  and `CoxeterMatrix.HeckeAlgebra.basisTw_repr_apply` in
  `TauCeti.GroupTheory.Coxeter.Hecke.Basis`.
-/

public section

noncomputable section

namespace CoxeterSystem

open Finsupp

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
variable (ρ : W →* (A ≃ₐ[R] A))

/-- The regular skew nilCoxeter operator: translate the group label when lengths add,
and apply the group action to the coefficient. -/
def skewNilCoxeterOperator (v : W) : Module.End R (W →₀ A) := by
  classical
  exact Finsupp.lsum R fun w =>
    if cs.length (v * w) = cs.length v + cs.length w then
      (Finsupp.lsingle (v * w)).comp (ρ v).toLinearMap else 0

/-- The regular operator on a single coefficient. -/
theorem skewNilCoxeterOperator_single (v w : W) (a : A) :
    cs.skewNilCoxeterOperator ρ v (single w a) =
      if cs.length (v * w) = cs.length v + cs.length w then
        single (v * w) (ρ v a) else 0 := by
  classical
  simp only [skewNilCoxeterOperator, lsum_single]
  split_ifs <;> simp

/-- The identity gives the identity regular operator. -/
@[simp]
theorem skewNilCoxeterOperator_one : cs.skewNilCoxeterOperator ρ (1 : W) = 1 := by
  apply Finsupp.lhom_ext
  intro w a
  simp [skewNilCoxeterOperator_single]

/-- Evaluation at the identity detects the label of a regular operator. -/
@[simp]
theorem skewNilCoxeterOperator_single_one (v : W) :
    cs.skewNilCoxeterOperator ρ v (single 1 1) = single v 1 := by
  simp [skewNilCoxeterOperator_single]

/-- Regular skew operators obey the nilCoxeter multiplication rule. -/
theorem skewNilCoxeterOperator_mul (u v : W) :
    cs.skewNilCoxeterOperator ρ u * cs.skewNilCoxeterOperator ρ v =
      if cs.length (u * v) = cs.length u + cs.length v then
        cs.skewNilCoxeterOperator ρ (u * v) else 0 := by
  classical
  apply Finsupp.lhom_ext
  intro w a
  have h := cs.length_mul_add_and_iff u v w
  simp only [mul_apply_eq_comp, skewNilCoxeterOperator_single]
  split_ifs <;>
    simp_all [skewNilCoxeterOperator_single, map_mul, mul_assoc]

/-- Moving a coefficient past a regular operator applies the group action to it. -/
theorem skewNilCoxeterOperator_mul_smul (u : W) (a : A) (f : Module.End R (W →₀ A)) :
    cs.skewNilCoxeterOperator ρ u * (a • f) =
      ρ u a • (cs.skewNilCoxeterOperator ρ u * f) := by
  classical
  have h (x : W →₀ A) :
      cs.skewNilCoxeterOperator ρ u (a • x) =
        ρ u a • cs.skewNilCoxeterOperator ρ u x := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [smul_add, hx, hy]
    | single w b =>
      simp only [smul_single, smul_eq_mul, skewNilCoxeterOperator_single]
      split_ifs <;> simp [map_mul]
  apply LinearMap.ext
  intro x
  exact h (f x)

/-- The regular skew operators are independent over the coefficient algebra. -/
theorem linearIndependent_skewNilCoxeterOperator :
    LinearIndependent A (cs.skewNilCoxeterOperator ρ) := by
  apply LinearIndependent.of_comp (LinearMap.applyₗ' (R := R) A (single 1 1))
  have h : (⇑(LinearMap.applyₗ' (R := R) A (single 1 1)) ∘
      cs.skewNilCoxeterOperator ρ) =
      ⇑(Finsupp.basisSingleOne : Module.Basis W A (W →₀ A)) := by
    funext w
    simp [Finsupp.coe_basisSingleOne]
  rw [h]
  exact Finsupp.basisSingleOne.linearIndependent

private def skewSpan : Submodule A (Module.End R (W →₀ A)) :=
  Submodule.span A (Set.range (cs.skewNilCoxeterOperator ρ))

private theorem skewSpan_one : (1 : Module.End R (W →₀ A)) ∈ skewSpan cs ρ := by
  rw [← cs.skewNilCoxeterOperator_one ρ]
  exact Submodule.subset_span ⟨1, rfl⟩

private theorem skewSpan_mul {x y : Module.End R (W →₀ A)}
    (hx : x ∈ skewSpan cs ρ) (hy : y ∈ skewSpan cs ρ) : x * y ∈ skewSpan cs ρ := by
  classical
  have hT (u : W) {z : Module.End R (W →₀ A)} (hz : z ∈ skewSpan cs ρ) :
      cs.skewNilCoxeterOperator ρ u * z ∈ skewSpan cs ρ := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v, rfl⟩ := hz
      rw [skewNilCoxeterOperator_mul]
      split_ifs
      · exact Submodule.subset_span ⟨_, rfl⟩
      · exact Submodule.zero_mem _
    | zero => simp
    | add z t _ _ hz ht => simpa [mul_add] using add_mem hz ht
    | smul a z _ hz =>
      rw [skewNilCoxeterOperator_mul_smul]
      exact (skewSpan cs ρ).smul_mem _ hz
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    exact hT u hy
  | zero => simp
  | add x z _ _ hx hz => simpa [add_mul] using add_mem hx hz
  | smul a x _ hx => simpa only [smul_mul_assoc] using (skewSpan cs ρ).smul_mem a hx

/-- The skew nilCoxeter algebra of a Coxeter group acting on its coefficient algebra. -/
def skewNilCoxeterAlgebra : Subalgebra R (Module.End R (W →₀ A)) :=
  ((skewSpan cs ρ).restrictScalars R).toSubalgebra
    (skewSpan_one cs ρ) (fun _ _ => skewSpan_mul cs ρ)

/-- Membership is membership in the coefficient span of the regular skew operators. -/
@[simp]
theorem mem_skewNilCoxeterAlgebra_iff {f : Module.End R (W →₀ A)} :
    f ∈ cs.skewNilCoxeterAlgebra ρ ↔
      f ∈ Submodule.span A (Set.range (cs.skewNilCoxeterOperator ρ)) := Iff.rfl

/-- Coefficients act on the left, without a centrality assertion. -/
instance : Module A (cs.skewNilCoxeterAlgebra ρ) :=
  letI : SMul A (cs.skewNilCoxeterAlgebra ρ) :=
    ⟨fun a x => ⟨a • x.val, (cs.mem_skewNilCoxeterAlgebra_iff ρ).mpr
      (Submodule.smul_mem _ a ((cs.mem_skewNilCoxeterAlgebra_iff ρ).mp x.property))⟩⟩
  Subtype.val_injective.module A (cs.skewNilCoxeterAlgebra ρ).val.toAddMonoidHom
    (fun _ _ => rfl)

-- The transfer keeps the pointwise scalar action. When A = R, this agrees by
-- construction with the subalgebra's canonical R-module structure.
instance : IsScalarTower R A (cs.skewNilCoxeterAlgebra ρ) where
  smul_assoc r a x := Subtype.ext (smul_assoc r a x.val)

/-- Left coefficient multiplication commutes with multiplying on the right. -/
instance : IsScalarTower A (cs.skewNilCoxeterAlgebra ρ) (cs.skewNilCoxeterAlgebra ρ) where
  smul_assoc a x y := Subtype.ext (smul_mul_assoc a x.val y.val)

/-- The coefficient action is the pointwise coefficient action on regular operators. -/
@[simp]
theorem coe_smul_skewNilCoxeterAlgebra (a : A) (x : cs.skewNilCoxeterAlgebra ρ) :
    (↑(a • x) : Module.End R (W →₀ A)) = a • (x : Module.End R (W →₀ A)) := (rfl)

/-- The standard skew nilCoxeter element indexed by `w`. -/
def skewNilCoxeterT (w : W) : cs.skewNilCoxeterAlgebra ρ :=
  ⟨cs.skewNilCoxeterOperator ρ w, Submodule.subset_span ⟨w, rfl⟩⟩

/-- A standard element acts by its regular skew operator. -/
@[simp]
theorem coe_skewNilCoxeterT (w : W) :
    (cs.skewNilCoxeterT ρ w : Module.End R (W →₀ A)) =
      cs.skewNilCoxeterOperator ρ w := (rfl)

/-- The identity standard element is the algebra unit. -/
@[simp]
theorem skewNilCoxeterT_one : cs.skewNilCoxeterT ρ (1 : W) = 1 :=
  Subtype.ext (cs.skewNilCoxeterOperator_one ρ)

/-- The standard basis over the moving coefficient algebra. -/
def skewNilCoxeterBasis : Module.Basis W A (cs.skewNilCoxeterAlgebra ρ) :=
  Module.Basis.span (cs.linearIndependent_skewNilCoxeterOperator ρ)

/-- The basis consists of the standard elements. -/
@[simp]
theorem skewNilCoxeterBasis_apply (w : W) :
    cs.skewNilCoxeterBasis ρ w = cs.skewNilCoxeterT ρ w :=
  Subtype.ext (Module.Basis.coe_span_apply (cs.linearIndependent_skewNilCoxeterOperator ρ) w)

/-- The multiplication table, including the coefficient twist and non-reduced vanishing. -/
theorem smul_skewNilCoxeterT_mul_smul_skewNilCoxeterT (u v : W) (a b : A) :
    (a • cs.skewNilCoxeterT ρ u) * (b • cs.skewNilCoxeterT ρ v) =
      if cs.length (u * v) = cs.length u + cs.length v then
        (a * ρ u b) • cs.skewNilCoxeterT ρ (u * v) else 0 := by
  classical
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, coe_smul_skewNilCoxeterAlgebra, coe_skewNilCoxeterT]
  rw [smul_mul_assoc, skewNilCoxeterOperator_mul_smul, smul_smul,
    skewNilCoxeterOperator_mul]
  split_ifs <;> simp

/-- A standard element moves a coefficient through any element, twisting it by its action. -/
theorem skewNilCoxeterT_mul_smul (u : W) (a : A) (y : cs.skewNilCoxeterAlgebra ρ) :
    cs.skewNilCoxeterT ρ u * (a • y) = ρ u a • (cs.skewNilCoxeterT ρ u * y) := by
  apply Subtype.ext
  simpa only [Subalgebra.coe_mul, coe_smul_skewNilCoxeterAlgebra, coe_skewNilCoxeterT]
    using cs.skewNilCoxeterOperator_mul_smul ρ u a y.val

/-- Standard elements obey nilCoxeter multiplication. -/
theorem skewNilCoxeterT_mul (u v : W) :
    cs.skewNilCoxeterT ρ u * cs.skewNilCoxeterT ρ v =
      if cs.length (u * v) = cs.length u + cs.length v then
        cs.skewNilCoxeterT ρ (u * v) else 0 := by
  classical
  simpa using cs.smul_skewNilCoxeterT_mul_smul_skewNilCoxeterT ρ u v 1 1

/-- Standard elements multiply to the element of the product when lengths add. -/
@[simp]
theorem skewNilCoxeterT_mul_of_length_eq {u v : W}
    (h : cs.length (u * v) = cs.length u + cs.length v) :
    cs.skewNilCoxeterT ρ u * cs.skewNilCoxeterT ρ v = cs.skewNilCoxeterT ρ (u * v) := by
  simp [skewNilCoxeterT_mul, h]

/-- Standard elements multiply to zero when lengths do not add. -/
@[simp]
theorem skewNilCoxeterT_mul_of_length_ne {u v : W}
    (h : cs.length (u * v) ≠ cs.length u + cs.length v) :
    cs.skewNilCoxeterT ρ u * cs.skewNilCoxeterT ρ v = 0 := by
  simp [skewNilCoxeterT_mul, h]

/-- Coefficient multiples multiply with the prescribed twist when lengths add. -/
@[simp]
theorem smul_skewNilCoxeterT_mul_smul_skewNilCoxeterT_of_length_eq {u v : W} (a b : A)
    (h : cs.length (u * v) = cs.length u + cs.length v) :
    (a • cs.skewNilCoxeterT ρ u) * (b • cs.skewNilCoxeterT ρ v) =
      (a * ρ u b) • cs.skewNilCoxeterT ρ (u * v) := by
  simp [smul_skewNilCoxeterT_mul_smul_skewNilCoxeterT, h]

/-- Coefficient multiples multiply to zero when lengths do not add. -/
@[simp]
theorem smul_skewNilCoxeterT_mul_smul_skewNilCoxeterT_of_length_ne {u v : W} (a b : A)
    (h : cs.length (u * v) ≠ cs.length u + cs.length v) :
    (a • cs.skewNilCoxeterT ρ u) * (b • cs.skewNilCoxeterT ρ v) = 0 := by
  simp [smul_skewNilCoxeterT_mul_smul_skewNilCoxeterT, h]

/-- Coordinates are recovered by evaluating at the identity basis vector. -/
@[simp]
theorem skewNilCoxeterBasis_repr (x : cs.skewNilCoxeterAlgebra ρ) :
    (cs.skewNilCoxeterBasis ρ).repr x = (x : Module.End R (W →₀ A)) (single 1 1) := by
  let ev : cs.skewNilCoxeterAlgebra ρ →ₗ[A] W →₀ A :=
    { toFun := fun x => x.val (single 1 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : (cs.skewNilCoxeterBasis ρ).repr.toLinearMap = ev := by
    apply (cs.skewNilCoxeterBasis ρ).ext
    intro w
    rw [LinearEquiv.coe_toLinearMap, Module.Basis.repr_self]
    dsimp only [ev]
    rw [skewNilCoxeterBasis_apply]
    exact (cs.skewNilCoxeterOperator_single_one ρ w).symm
  exact LinearMap.congr_fun h x

/-- The skew nilCoxeter algebra is free over its coefficient algebra. -/
instance : Module.Free A (cs.skewNilCoxeterAlgebra ρ) :=
  .of_basis (cs.skewNilCoxeterBasis ρ)

/-- For a finite Coxeter group the skew algebra is a finite coefficient module. -/
instance [Finite W] : Module.Finite A (cs.skewNilCoxeterAlgebra ρ) :=
  .of_basis (cs.skewNilCoxeterBasis ρ)

/-- The coefficient ring embeds as multiplication operators. -/
def skewNilCoxeterCoeff : A →ₐ[R] cs.skewNilCoxeterAlgebra ρ :=
  (Algebra.lsmul R R (W →₀ A)).codRestrict (cs.skewNilCoxeterAlgebra ρ) fun a => by
    rw [Algebra.lsmul_eq_smul_one]
    exact (cs.mem_skewNilCoxeterAlgebra_iff ρ).mpr
      (Submodule.smul_mem _ a (skewSpan_one cs ρ))

/-- Embedded coefficients act by pointwise scalar multiplication. -/
@[simp]
theorem coe_skewNilCoxeterCoeff (a : A) :
    (cs.skewNilCoxeterCoeff ρ a : Module.End R (W →₀ A)) =
      Algebra.lsmul R R (W →₀ A) a :=
  AlgHom.coe_codRestrict _ _ _ _

/-- Left multiplication by an embedded coefficient is the coefficient-module action. -/
@[simp]
theorem skewNilCoxeterCoeff_mul (a : A) (x : cs.skewNilCoxeterAlgebra ρ) :
    cs.skewNilCoxeterCoeff ρ a * x = a • x := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, coe_skewNilCoxeterCoeff, coe_smul_skewNilCoxeterAlgebra]
  ext f
  simp

/-- Standard elements move embedded coefficients by the prescribed action. -/
theorem skewNilCoxeterT_mul_skewNilCoxeterCoeff (w : W) (a : A) :
    cs.skewNilCoxeterT ρ w * cs.skewNilCoxeterCoeff ρ a =
      cs.skewNilCoxeterCoeff ρ (ρ w a) * cs.skewNilCoxeterT ρ w := by
  rw [skewNilCoxeterCoeff_mul]
  have h := cs.smul_skewNilCoxeterT_mul_smul_skewNilCoxeterT ρ w 1 1 a
  have hc : cs.skewNilCoxeterCoeff ρ a = a • cs.skewNilCoxeterT ρ 1 := by
    rw [skewNilCoxeterT_one, ← skewNilCoxeterCoeff_mul, mul_one]
  rw [hc]
  simpa using h

/-- The coefficient embedding is injective even over the zero ring. -/
theorem skewNilCoxeterCoeff_injective : Function.Injective (cs.skewNilCoxeterCoeff ρ) := by
  intro a b h
  have h' := congrArg (fun x : cs.skewNilCoxeterAlgebra ρ =>
    ((x : Module.End R (W →₀ A)) (single 1 1)) 1) h
  simpa [Algebra.lsmul_apply] using h'

section Lift

variable {D : Type*} [Semiring D] [Algebra R D]
variable (f : A →ₐ[R] D) (T : W → D)

private def skewLiftLinear : cs.skewNilCoxeterAlgebra ρ →ₗ[R] D :=
  (Finsupp.lsum R fun w => (LinearMap.mulRight R (T w)).comp f.toLinearMap).comp
    ((LinearMap.applyₗ (single 1 1)).comp (cs.skewNilCoxeterAlgebra ρ).val.toLinearMap)

private theorem skewLiftLinear_smul_skewNilCoxeterT (a : A) (w : W) :
    skewLiftLinear cs ρ f T (a • cs.skewNilCoxeterT ρ w) = f a * T w := by
  simp [skewLiftLinear]

private theorem skewLiftLinear_mul
    (h_mul : ∀ u v, T u * T v =
      if cs.length (u * v) = cs.length u + cs.length v then T (u * v) else 0)
    (h_twist : ∀ w a, T w * f a = f (ρ w a) * T w)
    (x y : cs.skewNilCoxeterAlgebra ρ) :
    skewLiftLinear cs ρ f T (x * y) =
      skewLiftLinear cs ρ f T x * skewLiftLinear cs ρ f T y := by
  classical
  obtain ⟨x, rfl⟩ := (cs.skewNilCoxeterBasis ρ).repr.symm.surjective x
  obtain ⟨y, rfl⟩ := (cs.skewNilCoxeterBasis ρ).repr.symm.surjective y
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x z hx hz => simp only [map_add, add_mul, hx, hz]
  | single u a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz => simp only [map_add, mul_add, hy, hz]
    | single v b =>
      simp only [Module.Basis.repr_symm_single, skewNilCoxeterBasis_apply]
      rw [smul_skewNilCoxeterT_mul_smul_skewNilCoxeterT]
      have h : (f a * T u) * (f b * T v) = (f a * f (ρ u b)) * (T u * T v) := by
        simp only [mul_assoc, ← mul_assoc (T u) (f b), h_twist]
      split_ifs with hlen <;>
        simp [skewLiftLinear_smul_skewNilCoxeterT, h, h_mul, hlen, map_mul]

/-- The universal property: compatible coefficient and nilCoxeter assignments extend to
an algebra map. Compatibility means `T_w f(a) = f(w(a)) T_w`. -/
def skewNilCoxeterLift (h_one : T 1 = 1)
    (h_mul : ∀ u v, T u * T v =
      if cs.length (u * v) = cs.length u + cs.length v then T (u * v) else 0)
    (h_twist : ∀ w a, T w * f a = f (ρ w a) * T w) :
    cs.skewNilCoxeterAlgebra ρ →ₐ[R] D :=
  AlgHom.ofLinearMap (skewLiftLinear cs ρ f T)
    (by simpa [h_one] using skewLiftLinear_smul_skewNilCoxeterT cs ρ f T 1 1)
    (skewLiftLinear_mul cs ρ f T h_mul h_twist)

/-- A lift sends a coefficient multiple of a standard element to its prescribed product. -/
@[simp]
theorem skewNilCoxeterLift_smul_skewNilCoxeterT (h_one) (h_mul) (h_twist) (a : A) (w : W) :
    cs.skewNilCoxeterLift ρ f T h_one h_mul h_twist (a • cs.skewNilCoxeterT ρ w) =
      f a * T w :=
  skewLiftLinear_smul_skewNilCoxeterT cs ρ f T a w

/-- A lift recovers the prescribed standard elements. -/
@[simp]
theorem skewNilCoxeterLift_skewNilCoxeterT (h_one) (h_mul) (h_twist) (w : W) :
    cs.skewNilCoxeterLift ρ f T h_one h_mul h_twist (cs.skewNilCoxeterT ρ w) = T w := by
  simpa using cs.skewNilCoxeterLift_smul_skewNilCoxeterT ρ f T h_one h_mul h_twist 1 w

/-- A lift recovers the coefficient homomorphism. -/
@[simp]
theorem skewNilCoxeterLift_skewNilCoxeterCoeff (h_one) (h_mul) (h_twist) (a : A) :
    cs.skewNilCoxeterLift ρ f T h_one h_mul h_twist (cs.skewNilCoxeterCoeff ρ a) = f a := by
  have h := cs.skewNilCoxeterLift_smul_skewNilCoxeterT ρ f T h_one h_mul h_twist a 1
  simpa [h_one, ← cs.skewNilCoxeterCoeff_mul ρ a] using h

/-- Algebra maps are determined by coefficients and standard elements. -/
@[ext]
theorem skewNilCoxeterAlgebra_hom_ext {g h : cs.skewNilCoxeterAlgebra ρ →ₐ[R] D}
    (hc : ∀ a, g (cs.skewNilCoxeterCoeff ρ a) = h (cs.skewNilCoxeterCoeff ρ a))
    (hT : ∀ w, g (cs.skewNilCoxeterT ρ w) = h (cs.skewNilCoxeterT ρ w)) : g = h := by
  apply AlgHom.toLinearMap_injective
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := (cs.skewNilCoxeterBasis ρ).repr.symm.surjective x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp_all
  | single w a =>
    simp only [Module.Basis.repr_symm_single, skewNilCoxeterBasis_apply,
      ← skewNilCoxeterCoeff_mul, AlgHom.toLinearMap_apply, map_mul, hc, hT]

end Lift

end CoxeterSystem
