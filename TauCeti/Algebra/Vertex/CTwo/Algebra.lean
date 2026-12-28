/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.CTwo.Basic
public import TauCeti.RingTheory.Poisson.Basic
public import Mathlib.LinearAlgebra.Quotient.Bilinear
import TauCeti.Algebra.Vertex.Borcherds.Basic

/-!
# The `C₂`-algebra of a vertex algebra

Let `V` be a formal vertex algebra over a commutative `ℚ`-algebra `R`. Zhu's `C₂`-algebra is the
quotient `R_V = V / C₂(V)` by the span of all `a₍₋₂₎ b`. The products `a₍₋₁₎ b` and `a₍₀₎ b`
descend to it, and make it a commutative Poisson algebra:

* `[a] [b] = [a₍₋₁₎ b]` is commutative and associative, with unit the vacuum class;
* `{[a], [b]} = [a₍₀₎ b]` is a Poisson bracket.

No grading, conformal vector or finiteness is assumed. A morphism `V → W` of vertex algebras
induces a homomorphism `R_V → R_W` of Poisson algebras, functorially. The vertex algebra `V` is
`C₂`-cofinite over `R` when `Module.Finite R R_V`.

## Main definitions

* `TauCeti.FormalVertexAxioms.CTwoAlgebra`: the quotient `R_V = V / C₂(V)`, with its `CommRing` and
  `Algebra R` structures.
* `TauCeti.FormalVertexAxioms.CTwoAlgebra.mk`: the quotient map `V → R_V`.
* `TauCeti.FormalVertexAxioms.CTwoAlgebra.poissonBracket`: the Poisson bracket of `R_V`.
* `TauCeti.FormalVertexAxioms.CTwoAlgebra.lift`: the algebra homomorphism out of `R_V` induced by a
  linear map on `V` that kills all `a₍₋₂₎ b` and is multiplicative and unital for `a₍₋₁₎ b`.
* `TauCeti.FormalVertexAxioms.CTwoAlgebra.map`: the homomorphism `R_V → R_W` induced by a morphism
  of vertex algebras, and `TauCeti.FormalVertexAxioms.CTwoAlgebra.congr` for equivalences.

## Main results

* `TauCeti.FormalVertexAxioms.CTwoAlgebra.mk_ncoeff_neg_one` and
  `TauCeti.FormalVertexAxioms.CTwoAlgebra.poissonBracket_mk_mk`: the product and the bracket on
  classes of states.
* `TauCeti.FormalVertexAxioms.CTwoAlgebra.isPoissonHom_map`: `map` preserves the Poisson brackets.
* `TauCeti.FormalVertexAxioms.CTwoAlgebra.map_id` and
  `TauCeti.FormalVertexAxioms.CTwoAlgebra.map_comp`: functoriality.

## References

* Y. Zhu, *Modular invariance of characters of vertex operator algebras*, J. Amer. Math. Soc. 9
  (1996), 237–302, §4.4.
* H. Li, *Abelianizing vertex algebras*, Comm. Math. Phys. 259 (2005), 391–411.
* T. Arakawa, *A remark on the `C₂`-cofiniteness condition on vertex algebras*, Math. Z. 270
  (2012), 559–575.
-/

public section

noncomputable section

open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms

variable {R V W U : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]

/-- **Zhu's `C₂`-algebra** `R_V = V / C₂(V)` of a formal vertex algebra: the quotient of the state
space by the span of all `a₍₋₂₎ b`. -/
def CTwoAlgebra (A : FormalVertexAxioms R V) : Type _ :=
  V ⧸ A.cTwoSpan

namespace CTwoAlgebra

variable (A : FormalVertexAxioms R V)

instance : AddCommGroup A.CTwoAlgebra :=
  inferInstanceAs (AddCommGroup (V ⧸ A.cTwoSpan))

instance : Module R A.CTwoAlgebra :=
  inferInstanceAs (Module R (V ⧸ A.cTwoSpan))

/-- The quotient map `V → R_V`, `a ↦ [a]`. -/
def mk : V →ₗ[R] A.CTwoAlgebra :=
  A.cTwoSpan.mkQ

variable {A}

/-- Every element of `R_V` is the class of a state. -/
theorem mk_surjective : Function.Surjective (mk A) :=
  A.cTwoSpan.mkQ_surjective

/-- Induction on the classes of states. -/
@[elab_as_elim]
theorem induction_on {P : A.CTwoAlgebra → Prop} (x : A.CTwoAlgebra) (h : ∀ a, P (mk A a)) : P x :=
  Submodule.Quotient.induction_on _ x h

/-- Two states have the same class exactly when their difference lies in `C₂(V)`. -/
theorem mk_eq_mk_iff {a b : V} : mk A a = mk A b ↔ a - b ∈ A.cTwoSpan :=
  Submodule.Quotient.eq _

/-- A state has class zero exactly when it lies in `C₂(V)`. -/
@[simp]
theorem mk_eq_zero_iff {a : V} : mk A a = 0 ↔ a ∈ A.cTwoSpan :=
  Submodule.Quotient.mk_eq_zero _

/-- The kernel of the quotient map is `C₂(V)`. -/
@[simp]
theorem ker_mk : LinearMap.ker (mk A) = A.cTwoSpan :=
  A.cTwoSpan.ker_mkQ

/-- The generators `a₍₋₂₎ b` of `C₂(V)` have class zero. -/
@[simp]
theorem mk_ncoeff_neg_two (a b : V) : mk A (((A.field a)[[-2]]) b) = 0 :=
  mk_eq_zero_iff.2 (A.ncoeff_neg_two_field_apply_mem_cTwoSpan a b)

/-- Translates have class zero: `[T a] = 0`. -/
@[simp]
theorem mk_translation (a : V) : mk A (A.translation a) = 0 :=
  mk_eq_zero_iff.2 (A.translation_apply_mem_cTwoSpan a)

/-! ### The commutative algebra structure -/

section Algebra

variable [Algebra ℚ R]

/-- Over a `ℚ`-algebra, `[a₍ₙ₎ b] = 0` for every `n ≤ -2`. -/
@[simp]
theorem mk_ncoeff_of_le_neg_two (a b : V) {n : ℤ} (hn : n ≤ -2) :
    mk A (((A.field a)[[n]]) b) = 0 :=
  let := Module.compHom V (algebraMap ℚ R)
  mk_eq_zero_iff.2 (A.ncoeff_field_apply_mem_cTwoSpan a b hn)

variable (A) in
/-- The `n`-th product `[a]₍ₙ₎ [b] = [a₍ₙ₎ b]` for `n ≤ 0`, as a bilinear map on `R_V`. It is the
multiplication for `n = -1` and the Poisson bracket for `n = 0`. -/
def nthProduct (n : ℤ) (hn : n ≤ 0) :
    A.CTwoAlgebra →ₗ[R] A.CTwoAlgebra →ₗ[R] A.CTwoAlgebra :=
  LinearMap.liftQ₂ A.cTwoSpan A.cTwoSpan
    (LinearMap.compr₂ (LinearMap.proj n ∘ₗ VertexOperator.ncoeff ∘ₗ A.field) (mk A))
    (fun _ ha ↦ LinearMap.ext fun b ↦ by
      let := Module.compHom V (algebraMap ℚ R)
      rw [LinearMap.compr₂_apply, LinearMap.zero_apply, mk_eq_zero_iff]
      simp only [LinearMap.comp_apply, LinearMap.proj_apply]
      exact A.ncoeff_field_apply_mem_cTwoSpan_right ha b hn)
    (fun _ hb ↦ LinearMap.ext fun a ↦ by
      let := Module.compHom V (algebraMap ℚ R)
      rw [LinearMap.flip_apply, LinearMap.compr₂_apply, LinearMap.zero_apply, mk_eq_zero_iff]
      simp only [LinearMap.comp_apply, LinearMap.proj_apply]
      exact A.ncoeff_field_apply_mem_cTwoSpan_left a hb hn)

/-- The descended `n`-th product on classes of states: `[a]₍ₙ₎ [b] = [a₍ₙ₎ b]`. -/
@[simp]
theorem nthProduct_mk_mk (n : ℤ) (hn : n ≤ 0) (a b : V) :
    nthProduct A n hn (mk A a) (mk A b) = mk A (((A.field a)[[n]]) b) := by
  rw [nthProduct]
  -- `mk A` is the quotient map of `C₂(V)`, in terms of which `liftQ₂_mk` is stated.
  exact LinearMap.liftQ₂_mk _ _ a b

/-- The descended `n`-th product is zero for `n ≤ -2`. -/
@[simp]
theorem nthProduct_of_le_neg_two {n : ℤ} (hn : n ≤ 0) (hn' : n ≤ -2) :
    nthProduct A n hn = 0 := by
  ext x y
  induction x using induction_on with | h a =>
  induction y using induction_on with | h b =>
  rw [nthProduct_mk_mk, mk_ncoeff_of_le_neg_two a b hn', LinearMap.zero_apply,
    LinearMap.zero_apply]

instance : Mul A.CTwoAlgebra :=
  ⟨fun x y ↦ nthProduct A (-1) (by norm_num) x y⟩

instance : One A.CTwoAlgebra :=
  ⟨mk A A.vacuum⟩

/-- The descended `(-1)`-product is the multiplication of `R_V`. -/
@[simp]
theorem nthProduct_neg_one (hn : (-1 : ℤ) ≤ 0) (x y : A.CTwoAlgebra) :
    nthProduct A (-1) hn x y = x * y :=
  (rfl)

/-- The class of the `(-1)`-product is the product of the classes: `[a₍₋₁₎ b] = [a] [b]`. -/
@[simp]
theorem mk_ncoeff_neg_one (a b : V) : mk A (((A.field a)[[-1]]) b) = mk A a * mk A b := by
  rw [← nthProduct_neg_one (by norm_num), nthProduct_mk_mk]

omit [Algebra ℚ R] in
/-- The vacuum class is the unit of `R_V`. -/
@[simp]
theorem mk_vacuum : mk A A.vacuum = 1 :=
  (rfl)

instance : CommRing A.CTwoAlgebra :=
  { (inferInstance : AddCommGroup A.CTwoAlgebra) with
    mul_assoc := fun x y z ↦ by
      let := Module.compHom V (algebraMap ℚ R)
      induction x using induction_on with | h a =>
      induction y using induction_on with | h b =>
      induction z using induction_on with | h c =>
      simpa only [← mk_ncoeff_neg_one, mk_eq_mk_iff] using
        A.ncoeff_neg_one_field_apply_assoc_mem_cTwoSpan a b c
    mul_comm := fun x y ↦ by
      let := Module.compHom V (algebraMap ℚ R)
      induction x using induction_on with | h a =>
      induction y using induction_on with | h b =>
      simpa only [← mk_ncoeff_neg_one, mk_eq_mk_iff] using
        A.ncoeff_neg_one_field_apply_comm_mem_cTwoSpan a b
    one_mul := fun x ↦ by
      induction x using induction_on with | h a =>
      rw [← mk_vacuum, ← mk_ncoeff_neg_one, A.ncoeff_neg_one_field_vacuum, one_apply_eq_self]
    mul_one := fun x ↦ by
      induction x using induction_on with | h a =>
      rw [← mk_vacuum, ← mk_ncoeff_neg_one, A.ncoeff_neg_one_field_apply_vacuum]
    left_distrib := fun x y z ↦ map_add (nthProduct A (-1) _ x) y z
    right_distrib := fun x y z ↦ LinearMap.map_add₂ (nthProduct A (-1) _) x y z
    zero_mul := fun x ↦ LinearMap.map_zero₂ (nthProduct A (-1) _) x
    mul_zero := fun x ↦ map_zero (nthProduct A (-1) _ x) }

instance : Algebra R A.CTwoAlgebra :=
  Algebra.ofModule (fun c x y ↦ LinearMap.map_smul₂ (nthProduct A (-1) _) c x y)
    (fun c x y ↦ map_smul (nthProduct A (-1) _ x) c y)

/-- The scalar map of `R_V` is `c ↦ [c |0⟩]`. -/
theorem algebraMap_apply (c : R) : algebraMap R A.CTwoAlgebra c = mk A (c • A.vacuum) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, mk_vacuum]

/-! ### The Poisson bracket -/

variable (A) in
/-- The **Poisson bracket** of the `C₂`-algebra: `{[a], [b]} = [a₍₀₎ b]`. -/
def poissonBracket : PoissonBracket R A.CTwoAlgebra :=
  letI := Module.compHom V (algebraMap ℚ R)
  have : HasUniqueDiv V := .of_module_rat V
  .ofBilinear (nthProduct A 0 le_rfl)
    (fun x ↦ by
      induction x using induction_on with | h a =>
      simpa using A.ncoeff_zero_field_apply_self_mem_cTwoSpan a)
    (fun x y z ↦ by
      induction x using induction_on with | h a =>
      induction y using induction_on with | h b =>
      induction z using induction_on with | h c =>
      rw [← mk_ncoeff_neg_one, nthProduct_mk_mk, A.ncoeff_zero_field_ncoeff_apply]
      simp only [map_add, mk_ncoeff_neg_one, nthProduct_mk_mk]
      ac_rfl)
    (fun x y z ↦ by
      induction x using induction_on with | h a =>
      induction y using induction_on with | h b =>
      induction z using induction_on with | h c =>
      -- Skew symmetry turns the cyclic form into the derivation property of `a₍₀₎`.
      have h₁ := A.ncoeff_field_apply_sub_negOnePow_smul_mem_cTwoSpan c a 0
      have h₂ := A.ncoeff_field_apply_sub_negOnePow_smul_mem_cTwoSpan c (((A.field a)[[0]]) b) 0
      simp only [zero_add, Int.negOnePow_one, Units.neg_smul, one_smul, ← mk_eq_mk_iff,
        map_neg] at h₁ h₂
      have h₃ := congrArg (nthProduct A 0 le_rfl (mk A b)) h₁
      simp only [map_neg, nthProduct_mk_mk] at h₃ ⊢
      rw [h₂, h₃, A.ncoeff_zero_field_ncoeff_apply a b c 0, map_add]
      abel)

/-- The descended zero product is the Poisson bracket of `R_V`. -/
@[simp]
theorem nthProduct_zero (hn : (0 : ℤ) ≤ 0) (x y : A.CTwoAlgebra) :
    nthProduct A 0 hn x y = poissonBracket A x y := by
  rw [poissonBracket, PoissonBracket.ofBilinear_apply]

/-- The Poisson bracket on classes of states: `{[a], [b]} = [a₍₀₎ b]`. -/
@[simp]
theorem poissonBracket_mk_mk (a b : V) :
    poissonBracket A (mk A a) (mk A b) = mk A (((A.field a)[[0]]) b) := by
  rw [poissonBracket, PoissonBracket.ofBilinear_apply, nthProduct_mk_mk]

/-- The zero product of a state with itself has class zero: `[a₍₀₎ a] = 0`. This is the bracket
`{[a], [a]}` after rewriting by `poissonBracket_mk_mk`. -/
@[simp]
theorem mk_ncoeff_zero_self (a : V) : mk A (((A.field a)[[0]]) a) = 0 :=
  let := Module.compHom V (algebraMap ℚ R)
  mk_eq_zero_iff.2 (A.ncoeff_zero_field_apply_self_mem_cTwoSpan a)

/-! ### The universal property -/

section Lift

variable {S : Type*} [Semiring S] [Algebra R S]

variable (A) in
/-- **The universal property of the `C₂`-algebra.** A linear map `f : V → S` into an `R`-algebra
that kills every `a₍₋₂₎ b`, sends `a₍₋₁₎ b` to `f a * f b` and sends the vacuum to `1` descends to
an algebra homomorphism `R_V → S`, `[a] ↦ f a`. -/
def lift (f : V →ₗ[R] S) (hC : ∀ a b, f (((A.field a)[[-2]]) b) = 0)
    (hmul : ∀ a b, f (((A.field a)[[-1]]) b) = f a * f b) (hvac : f A.vacuum = 1) :
    A.CTwoAlgebra →ₐ[R] S :=
  -- An `R`-module is an additive group, as `Submodule.liftQ` requires.
  letI := Module.addCommMonoidToAddCommGroup R (M := S)
  have hf : A.cTwoSpan ≤ LinearMap.ker f :=
    A.cTwoSpan_le_iff.2 fun a b ↦ LinearMap.mem_ker.2 (hC a b)
  letI g : A.CTwoAlgebra →ₗ[R] S := A.cTwoSpan.liftQ f hf
  -- `mk A` is the quotient map of `C₂(V)`, in terms of which `liftQ_apply` is stated.
  have hmk (a : V) : g (mk A a) = f a := A.cTwoSpan.liftQ_apply f a
  AlgHom.ofLinearMap g
    (by rw [← mk_vacuum, hmk, hvac]) (fun x y ↦ by
      induction x using induction_on with | h a =>
      induction y using induction_on with | h b =>
      rw [← mk_ncoeff_neg_one, hmk, hmk, hmk, hmul])

/-- The lift of `f` sends the class of a state `a` to `f a`. -/
@[simp]
theorem lift_mk (f : V →ₗ[R] S) (hC : ∀ a b, f (((A.field a)[[-2]]) b) = 0)
    (hmul : ∀ a b, f (((A.field a)[[-1]]) b) = f a * f b) (hvac : f A.vacuum = 1) (a : V) :
    lift A f hC hmul hvac (mk A a) = f a := by
  -- The additive group structure on `S` used in the definition of `lift`.
  let := Module.addCommMonoidToAddCommGroup R (M := S)
  rw [lift]
  -- `mk A` is the quotient map of `C₂(V)`, in terms of which `liftQ_apply` is stated.
  exact (AlgHom.ofLinearMap_apply _ _ _ _).trans (A.cTwoSpan.liftQ_apply f a)

/-- Algebra homomorphisms out of `R_V` agree once they agree on the classes of states. -/
@[ext]
theorem algHom_ext {f g : A.CTwoAlgebra →ₐ[R] S} (h : ∀ a, f (mk A a) = g (mk A a)) : f = g :=
  AlgHom.ext fun x ↦ induction_on x h

end Lift

end Algebra

/-! ### Functoriality -/

section Map

variable [Algebra ℚ R] {B : FormalVertexAxioms R W} {C : FormalVertexAxioms R U}

/-- The algebra homomorphism `R_V → R_W`, `[a] ↦ [f a]`, induced by a morphism of vertex
algebras. -/
def map (f : A.Hom B) : A.CTwoAlgebra →ₐ[R] B.CTwoAlgebra :=
  lift A (mk B ∘ₗ (f : V →ₗ[R] W)) (fun a b ↦ by simp) (fun a b ↦ by simp) (by simp)

/-- The induced homomorphism on classes of states. -/
@[simp]
theorem map_mk (f : A.Hom B) (a : V) : map f (mk A a) = mk B (f a) := by
  rw [map, lift_mk, LinearMap.comp_apply, Hom.coe_toLinearMap]

/-- The identity morphism induces the identity. -/
@[simp]
theorem map_id : map (Hom.id A) = AlgHom.id R A.CTwoAlgebra := by
  ext
  simp

/-- The homomorphism induced by a composite is the composite of the induced homomorphisms. -/
theorem map_comp (g : B.Hom C) (f : A.Hom B) : map (g.comp f) = (map g).comp (map f) := by
  ext
  simp

/-- The induced homomorphism is a homomorphism of Poisson algebras. -/
theorem isPoissonHom_map (f : A.Hom B) :
    (poissonBracket A).IsPoissonHom (poissonBracket B) (map f) := by
  refine PoissonBracket.isPoissonHom_iff.2 fun x y ↦ ?_
  induction x using induction_on with | h a =>
  induction y using induction_on with | h b =>
  simp

/-- The induced homomorphism preserves the Poisson brackets. -/
@[simp]
theorem map_poissonBracket (f : A.Hom B) (x y : A.CTwoAlgebra) :
    map f (poissonBracket A x y) = poissonBracket B (map f x) (map f y) :=
  (isPoissonHom_map f).map_apply x y

/-- A surjective morphism of vertex algebras induces a surjection of `C₂`-algebras. -/
theorem map_surjective {f : A.Hom B} (hf : Function.Surjective f) :
    Function.Surjective (map f) := fun y ↦ by
  induction y using induction_on with | h b =>
  obtain ⟨a, rfl⟩ := hf b
  exact ⟨mk A a, map_mk f a⟩

/-- An equivalence of vertex algebras induces an isomorphism of `C₂`-algebras. It preserves the
Poisson brackets by `congr_poissonBracket`. -/
def congr (e : A.Equiv B) : A.CTwoAlgebra ≃ₐ[R] B.CTwoAlgebra :=
  AlgEquiv.ofAlgHom (map e.toHom) (map e.symm.toHom)
    (by rw [← map_comp, Equiv.toHom_comp_symm, map_id])
    (by rw [← map_comp, Equiv.symm_comp_toHom, map_id])

/-- The isomorphism induced by an equivalence is the induced homomorphism. -/
@[simp]
theorem coe_congr (e : A.Equiv B) :
    (congr e : A.CTwoAlgebra →ₐ[R] B.CTwoAlgebra) = map e.toHom :=
  AlgEquiv.toAlgHom_ofAlgHom _ _ _ _

/-- The isomorphism induced by an equivalence, on classes of states. -/
@[simp]
theorem congr_mk (e : A.Equiv B) (a : V) : congr e (mk A a) = mk B (e a) :=
  (DFunLike.congr_fun (coe_congr e) (mk A a)).trans (by rw [map_mk, Equiv.coe_toHom])

/-- The isomorphism induced by an equivalence preserves the Poisson brackets. -/
@[simp]
theorem congr_poissonBracket (e : A.Equiv B) (x y : A.CTwoAlgebra) :
    congr e (poissonBracket A x y) = poissonBracket B (congr e x) (congr e y) := by
  induction x using induction_on with | h a =>
  induction y using induction_on with | h b =>
  simp

/-- The inverse equivalence induces the inverse isomorphism. -/
@[simp]
theorem congr_symm (e : A.Equiv B) : (congr e).symm = congr e.symm := by
  ext x
  rw [AlgEquiv.symm_apply_eq]
  induction x using induction_on with | h b =>
  simp

/-- The identity equivalence induces the identity. -/
@[simp]
theorem congr_refl : congr (Equiv.refl A) = AlgEquiv.refl := by
  ext x
  induction x using induction_on with | h a =>
  simp

/-- The isomorphism induced by a composite is the composite of the induced isomorphisms. -/
theorem congr_trans (e : A.Equiv B) (e' : B.Equiv C) :
    congr (e.trans e') = (congr e).trans (congr e') := by
  ext x
  induction x using induction_on with | h a =>
  simp

end Map

end CTwoAlgebra

end TauCeti.FormalVertexAxioms
