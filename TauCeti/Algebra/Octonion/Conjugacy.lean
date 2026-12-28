/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Octonion.Griess
import TauCeti.Algebra.Octonion.Semisimple
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Intertwiner
import TauCeti.LinearAlgebra.QuadraticForm.CartanDieudonne.Basic
import TauCeti.RepresentationTheory.BrauerNesbitt

/-!
# Griess's conjugacy theorem for G₂

The seven-dimensional representation determines a completely reducible homomorphism into
the automorphism group of the split octonions up to a single conjugation. This gives
uniqueness of a lift from the general linear group to G₂. We work over an algebraically
closed field of characteristic different from two.

The fixed-vector case is proved in `TauCeti.Algebra.Octonion.Griess`. In the remaining
case we use the octonions themselves as spinors. First make the given intertwiner
orthogonal by `LinearMap.BilinForm.exists_isometryEquiv_of_intertwine`. Each reflection
in a nonisotropic imaginary octonion lifts, up to sign, to left multiplication
on the full octonions.
Cartan–Dieudonné therefore gives a lift of the intertwiner. The scalar nucleus makes this
lift unique up to scalars, so it intertwines the two actions projectively.

The image of the unit under the lift spans a stable line. Without fixed imaginary vectors,
this line is either the scalar line or an imaginary line. In the second case one more
left multiplication sends it to the scalar line. Normalizing the resulting lift to fix
the unit makes it both multiplicative and equivariant.

## References

* R. L. Griess, Jr., *Basic conjugacy theorems for G₂*, Invent. Math. 121 (1995), 257–277,
  Theorem 1.
-/

public section

namespace TauCeti.Octonion

variable {K : Type*} [Field K] {Γ : Type*} [Group Γ]

/-! ### Lifting orthogonal transformations by left multiplication -/

private theorem exists_mulLeft_equiv {x : Octonion K} (hx : norm x ≠ 0) :
    ∃ L : Octonion K ≃ₗ[K] Octonion K, ∀ y, L y = x * y := by
  let f := LinearMap.mulLeft K x
  have hf : Function.Injective f := by
    intro y z h
    simp only [f, LinearMap.mulLeft_apply] at h
    apply smul_right_injective _ hx
    dsimp only
    rw [← conj_mul_mul, h, conj_mul_mul]
  exact ⟨LinearEquiv.ofInjectiveEndo f hf,
    fun y ↦ LinearMap.mulLeft_apply K x y⟩

private theorem mul_mul_eq_neg_reflection_mul (u x : imaginary K)
    [Invertible ((normQuadraticForm K).restrict (imaginary K) u)] (y : Octonion K) :
    (u : Octonion K) * (x * y) =
      (↑(-QuadraticMap.reflection ((normQuadraticForm K).restrict (imaginary K)) u x) :
        Octonion K) * (u * y) := by
  have h := conj_mul_mul_add_conj_mul_mul (u : Octonion K) x y
  have hu := mem_imaginary_iff_conj_eq_neg.mp u.property
  rw [hu, mem_imaginary_iff_conj_eq_neg.mp x.property, neg_mul, neg_mul] at h
  have hsq := conj_mul_mul (u : Octonion K) y
  rw [hu, neg_mul, neg_eq_iff_eq_neg] at hsq
  have hn : norm (u : Octonion K) ≠ 0 :=
    by simpa using (isUnit_of_invertible ((normQuadraticForm K).restrict (imaginary K) u)).ne_zero
  have hp : QuadraticMap.polar ((normQuadraticForm K).restrict (imaginary K)) u x =
      QuadraticMap.polar (normQuadraticForm K) u x := by simp [QuadraticMap.polar]
  simp only [QuadraticMap.reflection_apply_eq_sub_div, Submodule.coe_neg, Submodule.coe_sub,
    Submodule.coe_smul_of_tower, neg_mul, sub_mul, smul_mul_assoc, hsq, smul_neg, smul_smul,
    QuadraticMap.restrict_apply, normQuadraticForm_apply, div_mul_cancel₀ _ hn, hp]
  linear_combination (norm := module) -h

private theorem exists_lift_list
    (l : List (QuadraticMap.orthogonalGroup ((normQuadraticForm K).restrict (imaginary K))))
    (hl : ∀ r ∈ l, ∃ (u : imaginary K)
      (_ : Invertible ((normQuadraticForm K).restrict (imaginary K) u)),
      QuadraticMap.reflectionOrthogonal ((normQuadraticForm K).restrict (imaginary K)) u = r) :
    ∃ (T : Octonion K ≃ₗ[K] Octonion K) (a : K), norm (T 1) ≠ 0 ∧
      ∀ (x : imaginary K) (y : Octonion K),
        T (x * y) = (↑(a • l.prod.val x) : Octonion K) * T y := by
  induction l with
  | nil => exact ⟨LinearEquiv.refl K _, 1, by simp, by simp⟩
  | cons r l ih =>
    obtain ⟨u, hu, rfl⟩ := hl r (List.mem_cons_self ..)
    obtain ⟨T, a, ht, hT⟩ := ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs))
    have hn : norm (u : Octonion K) ≠ 0 :=
      by simpa using (isUnit_of_invertible ((normQuadraticForm K).restrict (imaginary K) u)).ne_zero
    obtain ⟨L, hL⟩ := exists_mulLeft_equiv hn
    refine ⟨T.trans L, -a, ?_, fun x y ↦ ?_⟩
    · rw [LinearEquiv.trans_apply, hL, norm_mul]
      exact mul_ne_zero hn ht
    simp only [LinearEquiv.trans_apply, hL, hT, List.prod_cons, Subgroup.coe_mul,
      mul_apply_eq_comp, QuadraticMap.coe_reflectionOrthogonal]
    rw [mul_mul_eq_neg_reflection_mul u (a • l.prod.val x)]
    simp

variable [NeZero (2 : K)]

private theorem polar_nondegenerate :
    ((normQuadraticForm K).restrict (imaginary K)).polarBilin.Nondegenerate := by
  let := invertibleOfNonzero (two_ne_zero : (2 : K) ≠ 0)
  rw [LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (QuadraticMap.isRefl_polarBilin _), QuadraticMap.polarBilin_restrict]
  exact separatingLeft_polarBilin_restrict_imaginary

private theorem exists_lift [IsAlgClosed K]
    {ρ ρ' : Γ →* automorphismGroup K (Octonion K)}
    (e : (imaginaryRep ρ).Equiv (imaginaryRep ρ')) :
    ∃ (T : Octonion K ≃ₗ[K] Octonion K) (f : imaginary K → imaginary K),
      norm (T 1) ≠ 0 ∧
      (∀ (x : imaginary K) (y : Octonion K), T (x * y) = (f x : Octonion K) * T y) ∧
      ∀ γ x, f (imaginaryRep ρ γ x) = imaginaryRep ρ' γ (f x) := by
  let Q := (normQuadraticForm K).restrict (imaginary K)
  have hB : Q.polarBilin.Nondegenerate := polar_nondegenerate
  have hs (x y : imaginary K) : Q.polarBilin y x = 1 * Q.polarBilin x y := by
    rw [one_mul, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
      QuadraticMap.polar_comm]
  have hinv (σ : Γ →* automorphismGroup K (Octonion K)) :
      Representation.IsInvariantForm (imaginaryRep σ) Q.polarBilin := by
    rw [QuadraticMap.polarBilin_restrict]
    exact isInvariantForm_imaginaryRep_polarBilin_restrict σ
  obtain ⟨g, hg⟩ := LinearMap.BilinForm.exists_isometryEquiv_of_intertwine
    two_ne_zero hB hB hs hs (X := imaginaryRep ρ) (X' := fun γ ↦ imaginaryRep ρ γ⁻¹)
    (Y := imaginaryRep ρ') (Y' := fun γ ↦ imaginaryRep ρ' γ⁻¹)
    (hinv ρ).apply_left (hinv ρ').apply_left e.toLinearEquiv
    (fun γ x ↦ DFunLike.congr_fun (e.isIntertwining' γ) x)
    (fun γ x ↦ DFunLike.congr_fun (e.isIntertwining' γ⁻¹) x)
  have hgQ : g.toLinearEquiv ∈ QuadraticMap.orthogonalGroup Q :=
    (QuadraticMap.mem_orthogonalGroup_iff_polar
      (isUnit_iff_ne_zero.mpr two_ne_zero |>.isSMulRegular K)).2 fun x y ↦ g.map_app y x
  obtain ⟨l, hl, -, hprod⟩ := QuadraticMap.exists_reflectionOrthogonal_list_prod_eq Q
    (QuadraticMap.nondegenerate_of_nondegenerate_polarBilin hB) ⟨_, hgQ⟩
  obtain ⟨T, a, ht, hT⟩ := exists_lift_list l hl
  rw [hprod] at hT
  exact ⟨T, fun x ↦ a • g x, ht, hT, fun γ x ↦ by simp only [hg, _root_.map_smul]⟩

/-! ### Uniqueness up to scalars -/

private theorem extend_mul {R : Type*} [CommRing R] [Invertible (2 : R)]
    {T S : Octonion R →ₗ[R] Octonion R} (hS : S 1 = 1)
    (h : ∀ (x : imaginary R) (y : Octonion R), T (x * y) = S x * T y)
    (x y : Octonion R) : T (x * y) = S x * T y := by
  have he := h ⟨_, sub_smul_one_mem_imaginary x⟩ y
  simpa only [sub_mul, smul_mul_assoc, one_mul, map_sub, _root_.map_smul, hS,
    sub_left_inj] using he

/-- The commutant of left multiplication by imaginary octonions consists of the scalars. -/
theorem forall_map_mul_imaginary_eq_iff {R : Type*} [CommRing R] [Invertible (2 : R)]
    {T : Octonion R →ₗ[R] Octonion R} :
    (∀ (x : imaginary R) (y : Octonion R), T (x * y) = x * T y) ↔
      ∃ a : R, T = a • LinearMap.id := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hm := extend_mul (T := T) (S := LinearMap.id) (LinearMap.id_apply _) h
    simp only [LinearMap.id_apply] at hm
    have ht (x : Octonion R) : T x = x * T 1 := by simpa using hm x 1
    have hn (x y : Octonion R) : x * T 1 * y = x * (T 1 * y) := by
      have ha := alternativeLaws.associator_swap_right x y (T 1)
      have hright : associator x y (T 1) = 0 := by
        rw [associator_apply, ← ht (x * y), ← ht y, hm, sub_self]
      apply sub_eq_zero.mp
      rw [← associator_apply, ha, hright, neg_zero]
    obtain ⟨a, ha⟩ := forall_mul_mul_eq_iff_exists_eq_smul_one.mp hn
    exact ⟨a, LinearMap.ext fun x ↦ by simp [ht x, ha, mul_smul_comm]⟩
  · rintro ⟨a, rfl⟩ x y
    simp [mul_smul_comm]

private theorem exists_smul_of_lifts {T U : Octonion K ≃ₗ[K] Octonion K}
    {f : imaginary K → imaginary K}
    (hT : ∀ (x : imaginary K) (y : Octonion K), T (x * y) = (f x : Octonion K) * T y)
    (hU : ∀ (x : imaginary K) (y : Octonion K), U (x * y) = (f x : Octonion K) * U y) :
    ∃ a : K, ∀ y, U y = a • T y := by
  let := invertibleOfNonzero (two_ne_zero : (2 : K) ≠ 0)
  obtain ⟨a, ha⟩ := (forall_map_mul_imaginary_eq_iff
    (T := (U.trans T.symm).toLinearMap)).mp (fun x y ↦ by
      apply T.injective
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
        hU, hT])
  refine ⟨a, fun y ↦ ?_⟩
  simpa using congrArg T (LinearMap.congr_fun ha y)

variable {ρ ρ' : Γ →* automorphismGroup K (Octonion K)}
  {T : Octonion K ≃ₗ[K] Octonion K} {f : imaginary K → imaginary K}

private theorem exists_smul_of_intertwine
    (hT : ∀ (x : imaginary K) (y : Octonion K), T (x * y) = (f x : Octonion K) * T y)
    (hf : ∀ γ x, f (imaginaryRep ρ γ x) = imaginaryRep ρ' γ (f x)) (γ : Γ) :
    ∃ a : K, ∀ y, (ρ' γ).val (T y) = a • T ((ρ γ).val y) := by
  apply exists_smul_of_lifts (T := (ρ γ).val.trans T) (U := T.trans (ρ' γ).val)
    (f := fun x ↦ f (imaginaryRep ρ γ x))
  · intro x y
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      map_mul_of_mem_automorphismGroup (ρ γ).property, ← coe_imaginaryRep_apply, hT]
  · intro x y
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hT,
      map_mul_of_mem_automorphismGroup (ρ' γ).property, hf, coe_imaginaryRep_apply]

/-! ### Recovering an automorphism from the lift -/

private theorem exists_conj_of_scalar
    (hT : ∀ (x : imaginary K) (y : Octonion K), T (x * y) = (f x : Octonion K) * T y)
    (hp : ∀ γ, ∃ a : K, ∀ y, (ρ' γ).val (T y) = a • T ((ρ γ).val y))
    {b : K} (hb : T 1 = b • 1) :
    ∃ g, ∀ γ, MulAut.conj g (ρ γ) = ρ' γ := by
  let := invertibleOfNonzero (two_ne_zero : (2 : K) ≠ 0)
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_smul, LinearEquiv.map_eq_zero_iff] at hb
    exact one_ne_zero (by simpa using congrArg Octonion.a hb : (1 : K) = 0)
  let g := T.trans (LinearEquiv.smulOfNeZero K _ b⁻¹ (inv_ne_zero hb0))
  have hg (x : Octonion K) : g x = b⁻¹ • T x := by simp [g]
  have hg1 : g 1 = 1 := by rw [hg, hb, inv_smul_smul₀ hb0]
  have hmul (x : imaginary K) (y : Octonion K) : g (x * y) = (f x : Octonion K) * g y := by
    rw [hg, hT, hg, mul_smul_comm]
  have hmem : g ∈ automorphismGroup K (Octonion K) := by
    apply mem_automorphismGroup_iff_map_mul.mpr
    refine extend_mul (T := g.toLinearMap) (S := g.toLinearMap) hg1 fun x y ↦ ?_
    have hx : g x = f x := by simpa only [mul_one, hg1] using hmul x 1
    rw [LinearEquiv.coe_toLinearMap, hmul, hx]
  refine ⟨⟨g, hmem⟩, fun γ ↦ ?_⟩
  obtain ⟨a, ha⟩ := hp γ
  have he (y : Octonion K) : (ρ' γ).val (g y) = a • g ((ρ γ).val y) := by
    rw [hg, _root_.map_smul, ha, hg, smul_comm]
  have ha1 : a = 1 := by
    simpa [hg1] using (congrArg Octonion.a (he 1)).symm
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
  refine Subtype.ext (LinearEquiv.ext fun y ↦ ?_)
  simpa [ha1, Subgroup.coe_mul] using (he y).symm

private theorem exists_conj_of_imaginary
    (hT : ∀ (x : imaginary K) (y : Octonion K), T (x * y) = (f x : Octonion K) * T y)
    (hp : ∀ γ, ∃ a : K, ∀ y, (ρ' γ).val (T y) = a • T ((ρ γ).val y))
    (ht : norm (T 1) ≠ 0) (h : trace (T 1) = 0) :
    ∃ g, ∀ γ, MulAut.conj g (ρ γ) = ρ' γ := by
  let u : imaginary K := ⟨T 1, mem_imaginary.mpr h⟩
  let Q := (normQuadraticForm K).restrict (imaginary K)
  have hu : Q u ≠ 0 := by simpa [Q, u] using ht
  let := invertibleOfNonzero hu
  obtain ⟨L, hL⟩ := exists_mulLeft_equiv ht
  -- Left multiplication by the image of the unit takes its line back to the scalar line.
  refine exists_conj_of_scalar (T := T.trans L)
    (f := fun x ↦ -QuadraticMap.reflection Q u (f x)) ?_ ?_ (b := -norm (T 1)) ?_
  · intro x y
    simp only [LinearEquiv.trans_apply, hL, hT]
    exact mul_mul_eq_neg_reflection_mul u (f x) (T y)
  · intro γ
    obtain ⟨a, ha⟩ := hp γ
    refine ⟨a * a, fun y ↦ ?_⟩
    simp only [LinearEquiv.trans_apply, hL, map_mul_of_mem_automorphismGroup (ρ' γ).property,
      ha, map_one_of_mem_automorphismGroup (ρ γ).property, smul_mul_assoc, mul_smul_comm,
      smul_smul]
  · rw [LinearEquiv.trans_apply, hL, mul_self, h, zero_smul, zero_sub, neg_smul]

private theorem eq_smul_one_of_stable_line (hρ' : (imaginaryRep ρ').invariants = ⊥)
    {z : Octonion K} (hz : trace z ≠ 0)
    (hl : ∀ γ, ∃ a : K, (ρ' γ).val z = a • z) :
    ∃ b : K, z = b • 1 := by
  let := invertibleOfNonzero (two_ne_zero : (2 : K) ≠ 0)
  let x : imaginary K := ⟨_, sub_smul_one_mem_imaginary z⟩
  have hx : x ∈ (imaginaryRep ρ').invariants := fun γ ↦ by
    obtain ⟨a, ha⟩ := hl γ
    have ha1 : a = 1 := by
      apply mul_right_cancel₀ hz
      rw [one_mul, ← smul_eq_mul, ← _root_.map_smul, ← ha,
        trace_map_of_mem_automorphismGroup (ρ' γ).property]
    refine Subtype.ext ?_
    rw [coe_imaginaryRep_apply]
    simp only [x, map_sub, _root_.map_smul, ha, ha1, one_smul,
      map_one_of_mem_automorphismGroup (ρ' γ).property]
  rw [hρ', Submodule.mem_bot] at hx
  exact ⟨_, sub_eq_zero.mp (congrArg Subtype.val hx)⟩

variable [IsAlgClosed K]

/-- **Griess's conjugacy criterion without fixed vectors.** If the representation on
imaginary octonions has no nonzero fixed vector, its isomorphism class determines the
homomorphism up to conjugacy, even without complete reducibility. -/
theorem exists_conj_eq_iff_of_invariants_imaginaryRep_eq_bot
    (h : (imaginaryRep ρ).invariants = ⊥) :
    (∃ g, ∀ γ, MulAut.conj g (ρ γ) = ρ' γ) ↔
      Nonempty ((imaginaryRep ρ).Equiv (imaginaryRep ρ')) := by
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨imaginaryRepConjEquiv g hg⟩, fun ⟨e⟩ ↦ ?_⟩
  have h' : (imaginaryRep ρ').invariants = ⊥ := by
    by_contra hn
    have hn := Submodule.nontrivial_iff_ne_bot.mpr hn
    exact (Submodule.nontrivial_iff_ne_bot.mp
      (e.invariantsLinearEquiv.toEquiv.nontrivial_congr.2 hn)) h
  obtain ⟨T, f, ht, hT, hf⟩ := exists_lift e
  have hp := exists_smul_of_intertwine hT hf
  by_cases hz : trace (T 1) = 0
  · exact exists_conj_of_imaginary hT hp ht hz
  obtain ⟨b, hb⟩ := eq_smul_one_of_stable_line h' hz fun γ ↦ by
    obtain ⟨a, ha⟩ := hp γ
    exact ⟨a, by simpa using ha 1⟩
  exact exists_conj_of_scalar hT hp hb

/-- **Griess's conjugacy theorem for G₂** (Theorem 1). If the representation on imaginary
octonions is completely reducible, two homomorphisms are conjugate by a single automorphism
exactly when their seven-dimensional representations are isomorphic. -/
theorem exists_conj_eq_iff_nonempty_imaginaryRep_equiv
    [(imaginaryRep ρ).IsSemisimpleRepresentation] :
    (∃ g, ∀ γ, MulAut.conj g (ρ γ) = ρ' γ) ↔
      Nonempty ((imaginaryRep ρ).Equiv (imaginaryRep ρ')) := by
  by_cases h : (imaginaryRep ρ).invariants = ⊥
  · exact exists_conj_eq_iff_of_invariants_imaginaryRep_eq_bot h
  · exact exists_conj_eq_iff_of_invariants_imaginaryRep_ne_bot h

/-- Griess's theorem on the full octonion algebra. A linear equivalence intertwining the
actions, one of which is completely reducible, can be replaced by an algebra automorphism. -/
theorem griess_conjugacy [(octonionRep ρ).IsSemisimpleRepresentation]
    (h : ∃ e : Octonion K ≃ₗ[K] Octonion K, ∀ γ x, e ((ρ γ).val x) = (ρ' γ).val (e x)) :
    ∃ g, ∀ γ, MulAut.conj g (ρ γ) = ρ' γ := by
  obtain ⟨e, he⟩ := h
  have := (isSemisimpleRepresentation_octonionRep_iff ρ).mp ‹_›
  rw [exists_conj_eq_iff_nonempty_imaginaryRep_equiv, ← nonempty_octonionRep_equiv_iff]
  exact ⟨.mk e fun γ ↦ LinearMap.ext fun x ↦ by simp [he]⟩

/-- **Acceptability of G₂ on completely reducible homomorphisms.** Elementwise conjugacy
implies conjugacy by one element, even for an infinite source group. -/
theorem exists_conj_eq_of_forall_isConj
    [(imaginaryRep ρ).IsSemisimpleRepresentation] [(imaginaryRep ρ').IsSemisimpleRepresentation]
    (h : ∀ γ, IsConj (ρ γ) (ρ' γ)) :
    ∃ g, ∀ γ, MulAut.conj g (ρ γ) = ρ' γ := by
  rw [exists_conj_eq_iff_nonempty_imaginaryRep_equiv]
  apply Representation.nonempty_equiv_of_charpoly_eq_of_isSemisimpleRepresentation
  intro γ
  rw [imaginaryRep_apply, imaginaryRep_apply]
  exact charpoly_restrictImaginary_eq_of_isConj (h γ)

end TauCeti.Octonion
