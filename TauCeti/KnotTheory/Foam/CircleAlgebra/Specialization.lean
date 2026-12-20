/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.Schur
public import TauCeti.KnotTheory.Foam.CircleAlgebra.DifferenceSchur
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Specialization of the equivariant circle presentation

Given coefficients `e₁, …, e_N` in a commutative ring `S`, the specialized circle algebra
has Chern generators `c₁, …, c_a` and `b₁, …, b_(N-a)`. For `a ≤ N` its
convolution relations express `c(t)b(t) = e(t)`; in general they prescribe coefficients
one through `N` of this equation. For any coefficient algebra `S` over
`R[e₁, …, e_N]`, this presentation is canonically the scalar extension of `CircleAlgebra R N a`.
No flatness assumption is needed: this is base change of a presented algebra, rather than
of a pairing radical.

The comparison retains the Chern generators and the integral Schur representatives, and
the complementary-Chern determinant of each difference-alphabet Schur decoration.
It applies in particular when all positive equivariant parameters vanish, as well as
to specialization in positive characteristic or to nonhomogeneous parameter values.
No assertion about grading is made for arbitrary specializations.

The Chern presentation follows H. Wu, *Equivariant colored sl(N)-homology for links*,
arXiv:1002.2662v2, §2.3. The construction reuses Mathlib's
`Algebra.TensorProduct.tensorQuotientEquiv` and `MvPolynomial.algebraTensorAlgEquiv`.
-/

public section

noncomputable section

namespace TauCeti.CircleAlgebra

open MvPolynomial
open scoped TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] {N a : ℕ}

/-- The convolution relation after assigning values to the equivariant parameters. -/
def specializationRelation (a : ℕ) (e : Fin N → S) (r : Fin N) :
    MvPolynomial (Fin a ⊕ Fin (N - a)) S :=
  (chernPolynomial (fun i : Fin a ↦ X (Sum.inl i)) *
    chernPolynomial (fun j : Fin (N - a) ↦ X (Sum.inr j))).coeff (r.val + 1) - C (e r)

/-- The specialized relation is the convolution coefficient minus its assigned parameter. -/
theorem specializationRelation_def (a : ℕ) (e : Fin N → S) (r : Fin N) :
    specializationRelation a e r =
      (chernPolynomial (fun i : Fin a ↦ X (Sum.inl i)) *
        chernPolynomial (fun j : Fin (N - a) ↦ X (Sum.inr j))).coeff (r.val + 1) - C (e r) :=
  (rfl)

/-- The specialized Chern relations generate the defining ideal. -/
def specializationIdeal (a : ℕ) (e : Fin N → S) :
    Ideal (MvPolynomial (Fin a ⊕ Fin (N - a)) S) :=
  Ideal.span (Set.range (specializationRelation a e))

/-- An ideal contains the specialized ideal exactly when it contains all its relations. -/
theorem specializationIdeal_le_iff (e : Fin N → S)
    (I : Ideal (MvPolynomial (Fin a ⊕ Fin (N - a)) S)) :
    specializationIdeal a e ≤ I ↔ ∀ r, specializationRelation a e r ∈ I := by
  simp only [specializationIdeal, Ideal.span_le, Set.range_subset_iff, SetLike.mem_coe]

/-- The specialized ideal is the span of the specified convolution relations. -/
theorem specializationIdeal_eq_span (a : ℕ) (e : Fin N → S) :
    specializationIdeal a e = Ideal.span (Set.range (specializationRelation a e)) := (rfl)

/-- The circle presentation with specified values of the equivariant parameters. -/
abbrev Specialization (a : ℕ) (e : Fin N → S) : Type _ :=
  MvPolynomial (Fin a ⊕ Fin (N - a)) S ⧸ specializationIdeal a e

/-- Coefficient substitution specializes each universal Chern relation. -/
@[simp] theorem _root_.RingHom.map_circleRelation (f : MvPolynomial (Fin N) R →+* S) (r : Fin N) :
    MvPolynomial.map f (circleRelation R N a r) =
      specializationRelation a (fun i ↦ f (X i)) r := by
  rw [circleRelation_def, map_sub, map_C,
    RingHom.map_coeff_mul_chernPolynomial]
  simp only [map_X, specializationRelation]

/-- Coefficient substitution sends the universal ideal onto the specialized ideal. -/
theorem _root_.RingHom.map_circleIdeal (f : MvPolynomial (Fin N) R →+* S) :
    (circleIdeal R N a).map (MvPolynomial.map f) =
      specializationIdeal a (fun i ↦ f (X i)) := by
  rw [circleIdeal_eq_span, Ideal.map_span, ← Set.range_comp]
  simp only [Function.comp_def, RingHom.map_circleRelation, specializationIdeal]

/-- Specialize the universal circle algebra along a specified map on equivariant coefficients. -/
def _root_.RingHom.specializeCircleAlgebra (f : MvPolynomial (Fin N) R →+* S) :
    CircleAlgebra R N a →+* Specialization a (fun i ↦ f (X i)) :=
  Ideal.quotientMap _ (MvPolynomial.map f) (by
    rw [← Ideal.map_le_iff_le_comap, RingHom.map_circleIdeal])

/-- Specialization applies the coefficient map to each polynomial representative. -/
@[simp] theorem _root_.RingHom.specializeCircleAlgebra_mk (f : MvPolynomial (Fin N) R →+* S)
    (p : CirclePolynomial R N a) :
    f.specializeCircleAlgebra (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (MvPolynomial.map f p) :=
  Ideal.quotientMap_mk

private theorem baseChangeIdeal [Algebra (MvPolynomial (Fin N) R) S] :
    specializationIdeal a (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X i)) =
      ((circleIdeal R N a).map
        (Algebra.TensorProduct.includeRightRingHom (A := S) (R := MvPolynomial (Fin N) R))).map
          (MvPolynomial.algebraTensorAlgEquiv (MvPolynomial (Fin N) R) S).toRingHom := by
  have h : (MvPolynomial.algebraTensorAlgEquiv (σ := Fin a ⊕ Fin (N - a))
      (MvPolynomial (Fin N) R) S).toRingHom.comp
      (Algebra.TensorProduct.includeRightRingHom (A := S) (B := CirclePolynomial R N a)
        (R := MvPolynomial (Fin N) R)) =
        MvPolynomial.map (algebraMap (MvPolynomial (Fin N) R) S) := by
    apply RingHom.ext
    intro p
    exact (MvPolynomial.algebraTensorAlgEquiv_tmul
      (MvPolynomial (Fin N) R) S 1 p).trans (one_smul _ _)
  rw [Ideal.map_map, h, RingHom.map_circleIdeal]

/-- Arbitrary scalar extension of the equivariant circle algebra is its specialized
Chern presentation. This holds over every commutative coefficient algebra, without flatness. -/
def baseChangeEquiv [Algebra (MvPolynomial (Fin N) R) S] :
    S ⊗[MvPolynomial (Fin N) R] CircleAlgebra R N a ≃ₐ[S]
      Specialization a (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X i)) :=
  (Algebra.TensorProduct.tensorQuotientEquiv
    (R := MvPolynomial (Fin N) R) S (CirclePolynomial R N a) S (circleIdeal R N a)).trans
      (Ideal.quotientEquivAlg _ _
        (MvPolynomial.algebraTensorAlgEquiv (MvPolynomial (Fin N) R) S) baseChangeIdeal)

/-- The Chern-presentation equivalence `baseChangeEquiv`, as an `S`-linear equivalence. It is built
from the underlying equivalence because `AlgEquiv.toLinearEquiv` does not elaborate through the
module structure of the quotient `Specialization`. -/
@[expose] def baseChangeSLinearEquiv [Algebra (MvPolynomial (Fin N) R) S] :
    S ⊗[MvPolynomial (Fin N) R] CircleAlgebra R N a ≃ₗ[S]
      Specialization a (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X i)) where
  __ := (baseChangeEquiv (R := R) (S := S) (N := N) (a := a)).toEquiv
  map_add' := map_add baseChangeEquiv
  map_smul' := map_smul baseChangeEquiv

@[simp] theorem baseChangeSLinearEquiv_apply [Algebra (MvPolynomial (Fin N) R) S]
    (z : S ⊗[MvPolynomial (Fin N) R] CircleAlgebra R N a) :
    baseChangeSLinearEquiv z = baseChangeEquiv (R := R) (S := S) (N := N) (a := a) z := rfl

@[simp] theorem baseChangeSLinearEquiv_symm_apply [Algebra (MvPolynomial (Fin N) R) S]
    (z : Specialization a (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X i))) :
    (baseChangeSLinearEquiv (R := R) (S := S) (N := N) (a := a)).symm z =
      (baseChangeEquiv (R := R) (S := S) (N := N) (a := a)).symm z := rfl

/-- On a pure tensor of a polynomial class, the comparison substitutes the coefficients
and multiplies by the scalar in the left tensor factor. -/
@[simp] theorem baseChangeEquiv_tmul_mk [Algebra (MvPolynomial (Fin N) R) S]
    (s : S) (p : CirclePolynomial R N a) :
    baseChangeEquiv (R := R) (S := S) (s ⊗ₜ Ideal.Quotient.mk (circleIdeal R N a) p) =
      Ideal.Quotient.mk _ (s • MvPolynomial.map (algebraMap (MvPolynomial (Fin N) R) S) p) := by
  simp only [baseChangeEquiv, AlgEquiv.trans_apply,
    Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul]
  exact (Ideal.quotientEquivAlg_mk _ _ _ _).trans
    (congrArg (Ideal.Quotient.mk _) (MvPolynomial.algebraTensorAlgEquiv_tmul _ _ _ _))

namespace Specialization

variable (a : ℕ) (e : Fin N → S)

/-- The first family of Chern generators in the specialized presentation. -/
def c (i : Fin a) : Specialization a e := Ideal.Quotient.mk _ (X (Sum.inl i))

/-- The complementary Chern generators in the specialized presentation. -/
def b (j : Fin (N - a)) : Specialization a e := Ideal.Quotient.mk _ (X (Sum.inr j))

/-- The integral Schur determinant, evaluated in the specialized circle presentation. -/
def schur (μ : YoungDiagram) : Specialization a e :=
  Ideal.Quotient.mk _ (circleSchurPolynomial S N a μ)

/-- The first Chern class is represented by its polynomial variable. -/
theorem c_eq_mk (i : Fin a) : c a e i =
    Ideal.Quotient.mk (specializationIdeal a e) (X (Sum.inl i)) := (rfl)

/-- The complementary Chern class is represented by its polynomial variable. -/
theorem b_eq_mk (j : Fin (N - a)) : b a e j =
    Ideal.Quotient.mk (specializationIdeal a e) (X (Sum.inr j)) := (rfl)

/-- The Schur class is represented by the integral Chern determinant. -/
theorem schur_eq_mk (μ : YoungDiagram) : schur a e μ =
    Ideal.Quotient.mk (specializationIdeal a e) (circleSchurPolynomial S N a μ) := (rfl)

@[simp] theorem schur_bot : schur a e ⊥ = 1 := by
  simp [schur]

/-- Maps from the specialized algebra are determined by the two Chern families. -/
@[ext] theorem hom_ext {T : Type*} [CommRing T] [Algebra S T]
    {f g : Specialization a e →ₐ[S] T}
    (hc : ∀ i, f (c a e i) = g (c a e i))
    (hb : ∀ j, f (b a e j) = g (b a e j)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  rintro (i | j)
  · exact hc i
  · exact hb j

/-- Evaluation in Chern families whose convolution has the prescribed coefficients.
Only the defining coefficients are required, so this universal map also exists for `a > N`. -/
def lift {T : Type*} [CommRing T] [Algebra S T]
    (x : Fin a → T) (y : Fin (N - a) → T)
    (h : ∀ r : Fin N, (chernPolynomial x * chernPolynomial y).coeff (r.val + 1) =
      algebraMap S T (e r)) : Specialization a e →ₐ[S] T :=
  Ideal.Quotient.liftₐ _ (aeval (Sum.elim x y)) (by
    intro p hp
    refine ((specializationIdeal_le_iff e _).mpr ?_ : specializationIdeal a e ≤
      RingHom.ker (aeval (R := S) (Sum.elim x y) : _ →+* T)) hp
    intro r
    apply RingHom.mem_ker.mpr
    rw [specializationRelation, map_sub, RingHom.map_coeff_mul_chernPolynomial,
      RingHom.coe_coe, aeval_C, sub_eq_zero]
    simpa only [RingHom.coe_coe, aeval_X, Sum.elim_inl, Sum.elim_inr] using h r)

/-- Evaluation of polynomial representatives under the universal map. -/
@[simp] theorem lift_mk {T : Type*} [CommRing T] [Algebra S T]
    (x : Fin a → T) (y : Fin (N - a) → T) (h) (p) :
    lift a e x y h (Ideal.Quotient.mk (specializationIdeal a e) p) =
      aeval (Sum.elim x y) p := (rfl)

@[simp] theorem lift_c {T : Type*} [CommRing T] [Algebra S T]
    (x : Fin a → T) (y : Fin (N - a) → T) (h) (i : Fin a) :
    lift a e x y h (c a e i) = x i := by simp [c]

@[simp] theorem lift_b {T : Type*} [CommRing T] [Algebra S T]
    (x : Fin a → T) (y : Fin (N - a) → T) (h) (j : Fin (N - a)) :
    lift a e x y h (b a e j) = y j := by simp [b]

/-- The defining convolution coefficients hold in the specialized quotient. -/
theorem coeff_mul_chernPolynomial (r : Fin N) :
    (chernPolynomial (c a e) * chernPolynomial (b a e)).coeff (r.val + 1) =
      algebraMap S (Specialization a e) (e r) := by
  have h : Ideal.Quotient.mk (specializationIdeal a e) (specializationRelation a e r) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self r))
  rw [specializationRelation, map_sub, sub_eq_zero,
    RingHom.map_coeff_mul_chernPolynomial] at h
  exact h

/-- Maps out of the specialized algebra are exactly Chern families satisfying its relations. -/
def homEquiv (T : Type*) [CommRing T] [Algebra S T] :
    (Specialization a e →ₐ[S] T) ≃
      {p : (Fin a → T) × (Fin (N - a) → T) // ∀ r : Fin N,
        (chernPolynomial p.1 * chernPolynomial p.2).coeff (r.val + 1) =
          algebraMap S T (e r)} where
  toFun f := ⟨(fun i ↦ f (c a e i), fun j ↦ f (b a e j)), fun r ↦ by
    have h := congrArg f (coeff_mul_chernPolynomial a e r)
    rw [← AlgHom.coe_toRingHom, RingHom.map_coeff_mul_chernPolynomial] at h
    simpa using h⟩
  invFun p := lift a e p.val.1 p.val.2 p.property
  left_inv f := by ext <;> simp
  right_inv p := by apply Subtype.ext; ext <;> simp

@[simp] theorem homEquiv_apply_val {T : Type*} [CommRing T] [Algebra S T]
    (f : Specialization a e →ₐ[S] T) :
    (homEquiv a e T f).val = (fun i ↦ f (c a e i), fun j ↦ f (b a e j)) := (rfl)

@[simp] theorem homEquiv_symm_apply {T : Type*} [CommRing T] [Algebra S T] (p) :
    (homEquiv a e T).symm p = lift a e p.val.1 p.val.2 p.property := (rfl)

/-- At rank `N = 1`, every specialization has circle algebra isomorphic to the coefficient ring `S`,
sending `c 0` to the specialized parameter `e 0`. -/
def rankOneEquiv (e : Fin 1 → S) : Specialization 1 e ≃ₐ[S] S :=
  AlgEquiv.ofAlgHom
    (lift 1 e (fun _ : Fin 1 ↦ e 0) (fun j : Fin 0 ↦ j.elim0) (fun r ↦ by
      have hr : r = 0 := Subsingleton.elim r 0
      subst hr
      rw [chernPolynomial_fin_zero, mul_one]
      exact chernPolynomial_coeff_succ (fun _ : Fin 1 ↦ e 0) 0))
    (Algebra.ofId S (Specialization 1 e))
    (by ext)
    (by
      refine hom_ext 1 e (fun i ↦ ?_) (fun j ↦ j.elim0)
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have hrel := coeff_mul_chernPolynomial 1 e 0
      have h0 : chernPolynomial (b 1 e) = 1 := chernPolynomial_fin_zero _
      rw [h0, mul_one, chernPolynomial_coeff_succ] at hrel
      simpa using hrel.symm)

/-- `Specialization.rankOneEquiv` sends `c 0` to `e 0`. -/
@[simp] theorem rankOneEquiv_c (e : Fin 1 → S) :
    rankOneEquiv e (c 1 e 0) = e 0 := by
  simp [rankOneEquiv]

/-- Changing coefficients specializes the parameters and preserves all Chern relations. -/
def map {T : Type*} [CommRing T] (f : S →+* T) :
    Specialization a e →+* Specialization a (fun i ↦ f (e i)) :=
  Ideal.quotientMap _ (MvPolynomial.map f) (by
    rw [← Ideal.map_le_iff_le_comap, specializationIdeal_eq_span, Ideal.map_span,
      ← Set.range_comp]
    apply Ideal.span_le.mpr
    rintro _ ⟨r, rfl⟩
    have h : MvPolynomial.map f (specializationRelation a e r) =
        specializationRelation a (fun i ↦ f (e i)) r := by
      rw [specializationRelation_def, map_sub, map_C,
        RingHom.map_coeff_mul_chernPolynomial]
      simp only [map_X, specializationRelation]
    rw [Function.comp_apply, h]
    exact Ideal.subset_span (Set.mem_range_self r))

/-- Coefficient change applies coefficientwise to polynomial representatives. -/
@[simp] theorem map_mk {T : Type*} [CommRing T] (f : S →+* T)
    (p : MvPolynomial (Fin a ⊕ Fin (N - a)) S) :
    map a e f (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (MvPolynomial.map f p) :=
  Ideal.quotientMap_mk

@[simp] theorem map_c {T : Type*} [CommRing T] (f : S →+* T) (i : Fin a) :
    map a e f (c a e i) = c a (fun r ↦ f (e r)) i := by simp [c]

@[simp] theorem map_b {T : Type*} [CommRing T] (f : S →+* T) (i : Fin (N - a)) :
    map a e f (b a e i) = b a (fun r ↦ f (e r)) i := by simp [b]

/-- Coefficient change preserves the prescribed Schur determinants. -/
@[simp] theorem map_schur {T : Type*} [CommRing T] (f : S →+* T) (μ : YoungDiagram) :
    map a e f (schur a e μ) = schur a (fun r ↦ f (e r)) μ := by simp [schur]

/-- Specializing by the identity coefficient map changes nothing. -/
@[simp] theorem map_id : map a e (RingHom.id S) = RingHom.id _ := by
  apply RingHom.ext
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact (map_mk a e (RingHom.id S) p).trans
    (congrArg (Ideal.Quotient.mk _) (MvPolynomial.map_id p))

/-- Two successive coefficient changes agree with their composite. -/
theorem map_comp {T U : Type*} [CommRing T] [CommRing U] (f : S →+* T) (g : T →+* U) :
    (map a (fun r ↦ f (e r)) g).comp (map a e f) = map a e (g.comp f) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply, map_mk, MvPolynomial.map_map]

end Specialization

/-- The scalar-extension comparison preserves the first Chern family. -/
@[simp] theorem baseChangeEquiv_tmul_c [Algebra (MvPolynomial (Fin N) R) S] (i : Fin a) :
    baseChangeEquiv (R := R) (S := S) (1 ⊗ₜ c (N := N) i) =
      Specialization.c a (fun r : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X r)) i := by
  rw [c_eq_mk, baseChangeEquiv_tmul_mk]
  simp [Specialization.c]

/-- The scalar-extension comparison preserves the complementary Chern family. -/
@[simp] theorem baseChangeEquiv_tmul_b [Algebra (MvPolynomial (Fin N) R) S]
    (i : Fin (N - a)) :
    baseChangeEquiv (R := R) (S := S) (1 ⊗ₜ b (a := a) i) =
      Specialization.b a (fun r : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X r)) i := by
  rw [b_eq_mk, baseChangeEquiv_tmul_mk]
  simp [Specialization.b]

/-- The explicit coefficient specialization agrees with the scalar-extension comparison. -/
theorem baseChangeEquiv_one_tmul [Algebra (MvPolynomial (Fin N) R) S]
    (z : CircleAlgebra R N a) :
    baseChangeEquiv (R := R) (S := S) (1 ⊗ₜ z) =
      RingHom.specializeCircleAlgebra (algebraMap (MvPolynomial (Fin N) R) S) z := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  simp

/-- Specialization sends the first Chern class to its namesake in the specialized quotient. -/
@[simp] theorem _root_.RingHom.specializeCircleAlgebra_c
    (f : MvPolynomial (Fin N) R →+* S) (i : Fin a) :
    RingHom.specializeCircleAlgebra f (c i) = Specialization.c a (fun r ↦ f (X r)) i := by
  rw [c_eq_mk, RingHom.specializeCircleAlgebra_mk]
  simp [Specialization.c]

/-- Specialization preserves complementary Chern classes. -/
@[simp] theorem _root_.RingHom.specializeCircleAlgebra_b
    (f : MvPolynomial (Fin N) R →+* S) (i : Fin (N - a)) :
    RingHom.specializeCircleAlgebra f (b i) = Specialization.b a (fun r ↦ f (X r)) i := by
  rw [b_eq_mk, RingHom.specializeCircleAlgebra_mk]
  simp [Specialization.b]

/-- Each equivariant parameter acquires its specified scalar value. -/
@[simp] theorem _root_.RingHom.specializeCircleAlgebra_e
    (f : MvPolynomial (Fin N) R →+* S) (i : Fin N) :
    RingHom.specializeCircleAlgebra (a := a) f (e i) =
      algebraMap S (Specialization a (fun r ↦ f (X r))) (f (X i)) := by
  rw [e_eq_mk, RingHom.specializeCircleAlgebra_mk, map_C]
  rfl

/-- In the admissible range the specialized coefficient relations give the full
factorization of the total Chern polynomial. -/
theorem Specialization.chernPolynomial_c_mul_chernPolynomial_b (e : Fin N → S) (ha : a ≤ N) :
    chernPolynomial (Specialization.c a e) * chernPolynomial (Specialization.b a e) =
      chernPolynomial (fun r ↦ algebraMap S (Specialization a e) (e r)) := by
  let f : MvPolynomial (Fin N) ℤ →+* S := MvPolynomial.eval₂Hom (Int.castRingHom S) e
  have hf : (fun r : Fin N ↦ f (X r)) = e :=
    funext fun r ↦ MvPolynomial.eval₂Hom_X' (Int.castRingHom S) e r
  have h := congrArg (Polynomial.map (RingHom.specializeCircleAlgebra (a := a) f))
    (TauCeti.CircleAlgebra.chernPolynomial_c_mul_chernPolynomial_b (R := ℤ) ha)
  simp only [Polynomial.map_mul, RingHom.map_chernPolynomial,
    RingHom.specializeCircleAlgebra_c, RingHom.specializeCircleAlgebra_b,
    RingHom.specializeCircleAlgebra_e] at h
  rw [hf] at h
  simpa only [f, MvPolynomial.eval₂Hom_X'] using h

/-- Scalar extension preserves every specified Schur class, including its equivariant
coefficient action. No basis assertion is needed for this comparison. -/
@[simp] theorem baseChangeEquiv_tmul_schur [Algebra (MvPolynomial (Fin N) R) S]
    (μ : YoungDiagram) :
    baseChangeEquiv (R := R) (S := S) (1 ⊗ₜ schur R N a μ) =
      Specialization.schur a
        (fun r : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X r)) μ := by
  rw [schur_eq_mk, baseChangeEquiv_tmul_mk, one_smul, MvPolynomial.map_map,
    RingHom.map_circleSchurPolynomial]
  rfl

/-- Specialization preserves the complete-symmetric Jacobi–Trudi determinant defining
any difference-alphabet Schur decoration, including when `a > N`. -/
theorem _root_.RingHom.specializeCircleAlgebra_differenceSchur_eq_det
    (f : MvPolynomial (Fin N) R →+* S) (μ : Set.Iic (YoungDiagram.rect a (N - a))) :
    f.specializeCircleAlgebra (differenceSchur R N a μ) =
      Matrix.det (Matrix.of fun i j : Fin a ↦
        chernDifferenceCoeff (Specialization.c a (fun r ↦ f (X r)))
          (fun r ↦ algebraMap S (Specialization a (fun r ↦ f (X r))) (f (X r)))
          ((μ.val.rowLen i : ℤ) - (i : ℤ) + (j : ℤ))) := by
  let φ : CircleAlgebra R N a →+* Specialization a (fun r ↦ f (X r)) :=
    f.specializeCircleAlgebra
  rw [differenceSchur_def]
  refine (φ.map_det (Matrix.of fun i j : Fin a ↦
    chernDifferenceCoeff (c (R := R) (N := N) (a := a)) e
      ((μ.val.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)))).trans ?_
  congr 1
  ext i j
  simpa [φ] using φ.map_chernDifferenceCoeff (c (R := R) (N := N) (a := a)) e
    ((μ.val.rowLen i : ℤ) - (i : ℤ) + (j : ℤ))

/-- Coefficient change preserves the explicit complementary-Chern determinant of a
difference-alphabet Schur decoration, without any flatness or characteristic assumption. -/
theorem _root_.RingHom.specializeCircleAlgebra_differenceSchur_eq_det_b
    (f : MvPolynomial (Fin N) R →+* S) (ha : a ≤ N) (μ : Set.Iic (YoungDiagram.rect a (N - a))) :
    f.specializeCircleAlgebra (differenceSchur R N a μ) =
      Matrix.det (Matrix.of fun i j : Fin a ↦
        (-1 : Specialization a (fun i ↦ f (X i))) ^
            ((μ.val.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)).toNat *
          elementaryCoefficient (Specialization.b a (fun i ↦ f (X i)))
            ((μ.val.rowLen i : ℤ) - (i : ℤ) + (j : ℤ))) := by
  rw [f.specializeCircleAlgebra_differenceSchur_eq_det]
  simp only [chernDifferenceCoeff_eq_of_mul _ _ _
    (Specialization.chernPolynomial_c_mul_chernPolynomial_b _ ha)]

end TauCeti.CircleAlgebra

