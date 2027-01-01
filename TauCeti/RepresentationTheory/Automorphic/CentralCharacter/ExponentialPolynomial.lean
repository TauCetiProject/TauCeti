/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.RepresentationTheory.Automorphic.CentralCharacter.Generalized
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Taylor
import TauCeti.Topology.Instances.Real.ForwardDiff
import TauCeti.Algebra.Group.Hom.Defs
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists
import TauCeti.RepresentationTheory.RightRegular

/-!
# Translation-finite functions and exponential polynomials

Let `A` be a commutative topological group and let `ℓ : A → ℝ` be an additive character that is a
quotient map with compact kernel. The main example is the idele class group of a number field with
`ℓ = log |·|`. An **exponential polynomial** on `A` is a finite sum `∑ χ, χ(a) P_χ(ℓ(a))` with
continuous characters `χ : A → ℂˣ` and polynomials `P_χ`. This file proves that the exponential
polynomials are exactly the continuous functions on `A` whose translates span a finite-dimensional
space, and that the polynomials `P_χ` are unique.

The proof uses the decomposition of a translation-finite function into functions with generalized
central characters, for the whole group `A`. The character of a component is continuous, because it
is also the character of a joint eigenvector among the translates, and after division by it the
component has trivial generalized character. So it remains to show that a continuous function `f`
with trivial generalized character is a polynomial in `ℓ`. Along the powers of an element `z` of the
kernel of `ℓ`, the function `n ↦ f(x zⁿ)` is a polynomial, because an iterated difference vanishes,
and it is bounded, because the kernel is compact. So `f` is a function of `ℓ`, and Fréchet's theorem
on functions of a real variable with vanishing iterated differences applies. This replaces the
ordinary differential equation with constant coefficients in the classical argument.

## Main definitions

* `TauCeti.exponentialPolynomial ℓ`: the linear map from finitely supported families of polynomials,
  indexed by the continuous characters of `A`, to functions on `A`.

## Main results

* `TauCeti.HasGeneralizedCentralCharacter.exists_eq_eval`: a continuous function with trivial
  generalized character for the whole group is a polynomial in `ℓ`. Here the group need not be
  commutative.
* `TauCeti.mem_range_exponentialPolynomial_iff`: the exponential polynomials are the
  translation-finite continuous functions.
* `TauCeti.exponentialPolynomial_injective`: uniqueness of the polynomials.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3, p. 195.
-/

public section

open Module Polynomial Topology
open scoped fwdDiff

namespace TauCeti

section Group

variable {A : Type*} [Group A] [TopologicalSpace A] [SeparatelyContinuousMul A] {f : A → ℂ}
  {ℓ : A → ℝ}

/-- The functions in the span of the right translates of a continuous function are continuous. -/
private theorem continuous_of_mem_span_rightRegular (hc : Continuous f) {g : A → ℂ}
    (hg : g ∈ Submodule.span ℂ (Set.range fun y ↦ Representation.rightRegular ℂ A ℂ y f)) :
    Continuous g := by
  have hle : Submodule.span ℂ (Set.range fun y ↦ Representation.rightRegular ℂ A ℂ y f) ≤
      LinearMap.range (FunLike.coeLinearMap ℂ C(A, ℂ)) :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun y ↦
      ⟨⟨fun x ↦ f (x * y), hc.comp (continuous_mul_const y)⟩, by ext; simp⟩
  obtain ⟨w, rfl⟩ := hle hg
  exact w.continuous

/-- A continuous function with trivial generalized central character for a subgroup `Z` is invariant
under right translation by every element of `Z` whose powers stay in a compact set. -/
theorem HasGeneralizedCentralCharacter.apply_mul_eq_of_isCompact
    {Z : Subgroup A} (hf : HasGeneralizedCentralCharacter Z 1 f) (hc : Continuous f) {z : A}
    (hzZ : z ∈ Z) {C : Set A} (hC : IsCompact C) (hz : ∀ n : ℕ, z ^ n ∈ C) (x : A) :
    f (x * z) = f x := by
  -- The function `n ↦ f (x zⁿ)` is a polynomial, and it is bounded.
  obtain ⟨n, hn⟩ := hasGeneralizedCentralCharacter_iff.1 hf ⟨z, hzZ⟩
  rw [one_apply, Units.val_one, one_smul] at hn
  have h0 : Δ_[1]^[n] (f ∘ fun k : ℕ ↦ x * z ^ k) = 0 := by
    rw [Representation.fwdDiff_iter_comp_eq_rightRegular_sub_one_pow (k := ℂ) (z := z)
      (fun k ↦ by rw [pow_succ, mul_assoc]), hn, Pi.zero_comp]
  obtain ⟨p, -, hp⟩ := exists_eq_eval_natCast_of_fwdDiff_iter_eq_zero
    (Nat.cast_ne_zero.2 n.factorial_ne_zero).isUnit (fwdDiff_iter_eq_zero_of_le h0 n.le_succ)
  obtain ⟨B, hB⟩ := (hC.image (hc.comp (continuous_const_mul x))).isBounded.exists_norm_le
  have hdeg : ¬ 0 < p.degree := fun h ↦ by
    have ht := Polynomial.tendsto_norm_atTop p h (z := fun k : ℕ ↦ (k : ℂ))
      (by simpa using tendsto_natCast_atTop_atTop (R := ℝ))
    obtain ⟨k, hk⟩ := (ht.eventually_gt_atTop B).exists
    exact hk.not_ge (hp k ▸ hB _ ⟨z ^ k, hz k, rfl⟩)
  rw [eq_C_of_degree_le_zero (not_lt.1 hdeg)] at hp
  have h1 := hp 1
  have h2 := hp 0
  simp only [Function.comp_apply, pow_one, pow_zero, mul_one, eval_C] at h1 h2
  rw [h1, h2]

/-- **Functions with trivial generalized central character are polynomials.** Let `ℓ` be an additive
character of `A` with values in `ℝ` that is a quotient map with compact kernel, such as `log |·|`
on the idele class group. Then a continuous function with trivial generalized central character for
the whole group is a polynomial in `ℓ`. -/
theorem HasGeneralizedCentralCharacter.exists_eq_eval
    (hf : HasGeneralizedCentralCharacter ⊤ 1 f) (hc : Continuous f)
    (hℓ : ∀ x y, ℓ (x * y) = ℓ x + ℓ y) (hq : IsQuotientMap ℓ) (hK : IsCompact (ℓ ⁻¹' {0})) :
    ∃ P : ℂ[X], ∀ x, f x = P.eval (ℓ x : ℂ) := by
  have hpow {z : A} (hz : ℓ z = 0) (n : ℕ) : ℓ (z ^ n) = 0 := by
    rw [map_pow_eq_nsmul_of_map_mul_eq_add hℓ, hz, nsmul_zero]
  have hfac : f.FactorsThrough ℓ := fun x y h ↦ by
    have hz : ℓ (x⁻¹ * y) = 0 := by
      have := hℓ x (x⁻¹ * y)
      rw [mul_inv_cancel_left, h] at this
      exact left_eq_add.1 this
    simpa using (hf.apply_mul_eq_of_isCompact hc (Subgroup.mem_top _) hK (hpow hz) x).symm
  obtain ⟨g, rfl⟩ := (Function.factorsThrough_iff f).1 hfac
  obtain ⟨P, hP⟩ := exists_forall_eq_eval_algebraMap_of_fwdDiff_iter_eq_zero
    (hq.continuous_iff.2 hc) fun m ↦ by
      obtain ⟨z, hz⟩ := hq.surjective (m : ℝ)⁻¹
      obtain ⟨n, hn⟩ := hasGeneralizedCentralCharacter_iff.1 hf ⟨z, trivial⟩
      rw [one_apply, Units.val_one, one_smul,
        Representation.rightRegular_sub_one_pow_comp fun x ↦ (hℓ x z).trans (by rw [hz])] at hn
      exact ⟨n, hq.surjective.injective_comp_right hn⟩
  exact ⟨P, fun x ↦ hP (ℓ x)⟩

end Group

section Monoid

variable {A : Type*} [Monoid A] [TopologicalSpace A] {ℓ : A → ℝ}

variable (ℓ) in
/-- The **exponential polynomial** `a ↦ ∑ χ, χ a * P_χ (ℓ a)` of a finitely supported family of
polynomials `P_χ`, indexed by the continuous characters `χ` of `A`. -/
noncomputable def exponentialPolynomial : ((A →ₜ* ℂˣ) →₀ ℂ[X]) →ₗ[ℂ] (A → ℂ) :=
  Finsupp.lsum ℂ fun χ ↦ LinearMap.pi fun a ↦ (χ a : ℂ) • Polynomial.leval (ℓ a : ℂ)

@[simp]
theorem exponentialPolynomial_apply (c : (A →ₜ* ℂˣ) →₀ ℂ[X]) (a : A) :
    exponentialPolynomial ℓ c a = c.sum fun χ P ↦ (χ a : ℂ) * P.eval (ℓ a : ℂ) := by
  simp [exponentialPolynomial, Finsupp.sum, Finset.sum_apply]

theorem exponentialPolynomial_single (χ : A →ₜ* ℂˣ) (P : ℂ[X]) :
    exponentialPolynomial ℓ (.single χ P) = fun a ↦ (χ a : ℂ) * P.eval (ℓ a : ℂ) := by
  ext a
  simp

/-- If `ℓ` is continuous, then every exponential polynomial is continuous. -/
theorem continuous_exponentialPolynomial (hℓ : Continuous ℓ) (c : (A →ₜ* ℂˣ) →₀ ℂ[X]) :
    Continuous (exponentialPolynomial ℓ c) := by
  rw [show exponentialPolynomial ℓ c = fun a ↦ ∑ χ ∈ c.support, (χ a : ℂ) * (c χ).eval (ℓ a : ℂ)
    from funext fun a ↦ by rw [exponentialPolynomial_apply, Finsupp.sum]]
  exact continuous_finsetSum _ fun χ _ ↦ (Units.continuous_val.comp χ.continuous).mul
    ((c χ).continuous.comp (Complex.continuous_ofReal.comp hℓ))

/-- If `ℓ` is additive, then the translates of an exponential polynomial span a finite-dimensional
space. -/
theorem isGFinite_exponentialPolynomial (hℓ : ∀ x y, ℓ (x * y) = ℓ x + ℓ y)
    (c : (A →ₜ* ℂˣ) →₀ ℂ[X]) :
    (Representation.rightRegular ℂ A ℂ).IsGFinite (exponentialPolynomial ℓ c) := by
  rw [← c.sum_single, Finsupp.sum, map_sum, ← Representation.mem_gFiniteSubmodule]
  refine sum_mem fun χ _ ↦ (Representation.mem_gFiniteSubmodule _).2 ?_
  -- The translates are `χ * Q(ℓ)` with `deg Q ≤ deg P`.
  generalize c χ = P
  refine .of_forall_apply_mem (W := (degreeLT ℂ (P.natDegree + 1)).map
    (exponentialPolynomial ℓ ∘ₗ Finsupp.lsingle χ)) fun y ↦ ?_
  refine ⟨(χ y : ℂ) • taylor (ℓ y : ℂ) P, Submodule.smul_mem _ _ (mem_degreeLT.2 ?_), ?_⟩
  · rw [degree_taylor]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast P.natDegree.lt_succ_self)
  · ext a
    simp [hℓ, taylor_eval, mul_assoc, mul_left_comm]

end Monoid

section Group

variable {A : Type*} [Group A] [TopologicalSpace A] {ℓ : A → ℝ}

/-- If `ℓ` is additive, then the exponential polynomial with one character `χ` has generalized
central character `χ`, restricted to `Z`. -/
theorem hasGeneralizedCentralCharacter_exponentialPolynomial_single
    (hℓ : ∀ x y, ℓ (x * y) = ℓ x + ℓ y) (Z : Subgroup A) (χ : A →ₜ* ℂˣ) (P : ℂ[X]) :
    HasGeneralizedCentralCharacter Z ((χ : A →* ℂˣ).comp Z.subtype)
      (exponentialPolynomial ℓ (.single χ P)) := by
  have hP : HasGeneralizedCentralCharacter Z 1 fun a ↦ P.eval (ℓ a : ℂ) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simpa [Pi.add_def] using hp.add hq
    | monomial n c =>
      have h : HasGeneralizedCentralCharacter Z 1 fun a ↦ (ℓ a : ℂ) :=
        hasGeneralizedCentralCharacter_one_of_map_mul_eq_add Z fun x y ↦ by simp [hℓ]
      have h' : HasGeneralizedCentralCharacter Z 1 (fun a ↦ (ℓ a : ℂ) ^ n) := by
        induction n with
        | zero => simpa [Function.const_def] using
            (hasCentralCharacter_one_const Z (1 : ℂ)).hasGeneralizedCentralCharacter
        | succ n ih =>
          convert ih.mul h using 1
          · exact (mul_one (1 : Z →* ℂˣ)).symm
          · ext a
            rw [Pi.mul_apply, pow_succ]
      simpa [Pi.smul_def] using h'.smul c
  rw [exponentialPolynomial_single]
  convert (hasCentralCharacter_val Z (χ : A →* ℂˣ)).hasGeneralizedCentralCharacter.mul hP using 1
  exact MonoidHom.ext fun z ↦ by simp

/-- **Uniqueness of the expansion**: if `ℓ` is additive and has infinitely many values, then an
exponential polynomial determines its coefficients. -/
theorem exponentialPolynomial_injective (hℓ : ∀ x y, ℓ (x * y) = ℓ x + ℓ y)
    (hinf : (Set.range ℓ).Infinite) : Function.Injective (exponentialPolynomial ℓ) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  have hind := (iSupIndep_generalizedCentralCharacterSubmodule (k := ℂ) (⊤ : Subgroup A)).comp
    (f := fun χ : A →ₜ* ℂˣ ↦ (χ : A →* ℂˣ).comp (⊤ : Subgroup A).subtype) fun χ χ' h ↦
      ContinuousMonoidHom.ext fun a ↦ DFunLike.congr_fun h (⟨a, trivial⟩ : (⊤ : Subgroup A))
  have hmem (χ : A →ₜ* ℂˣ) : exponentialPolynomial ℓ (.single χ (c χ)) ∈
      generalizedCentralCharacterSubmodule ⊤ ((χ : A →* ℂˣ).comp (⊤ : Subgroup A).subtype) :=
    mem_generalizedCentralCharacterSubmodule.2
      (hasGeneralizedCentralCharacter_exponentialPolynomial_single hℓ ⊤ χ (c χ))
  have h0 (χ : A →ₜ* ℂˣ) : exponentialPolynomial ℓ (.single χ (c χ)) = 0 := by
    refine Submodule.disjoint_def.1 (hind χ) _ (hmem χ) ?_
    have : exponentialPolynomial ℓ (.single χ (c χ)) = -exponentialPolynomial ℓ (c.erase χ) := by
      rw [eq_neg_iff_add_eq_zero, ← map_add, Finsupp.single_add_erase, hc]
    rw [this, ← (c.erase χ).sum_single, Finsupp.sum, map_sum]
    refine neg_mem (sum_mem fun χ' hχ' ↦ ?_)
    have hne : χ' ≠ χ := by
      rintro rfl
      simp at hχ'
    rw [Finsupp.erase_ne hne]
    exact Submodule.mem_iSup_of_mem χ' (Submodule.mem_iSup_of_mem hne (hmem χ'))
  refine Finsupp.ext fun χ ↦ Polynomial.eq_zero_of_infinite_isRoot _
    ((hinf.image Complex.ofReal_injective.injOn).mono ?_)
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  simpa [exponentialPolynomial_single] using congrFun (h0 χ) a

end Group

section CommGroup

variable {A : Type*} [CommGroup A] [TopologicalSpace A] {ℓ : A → ℝ}

/-- If a nonzero continuous function on a commutative group has a generalized central character `χ`
for the whole group, and its translates span a finite-dimensional space, then `χ` is continuous. -/
private theorem HasGeneralizedCentralCharacter.exists_continuousMonoidHom_eq
    [SeparatelyContinuousMul A] {f : A → ℂ} {χ : (⊤ : Subgroup A) →* ℂˣ}
    (hf : HasGeneralizedCentralCharacter ⊤ χ f) (hc : Continuous f)
    (hfin : (Representation.rightRegular ℂ A ℂ).IsGFinite f) (h0 : f ≠ 0) :
    ∃ η : A →ₜ* ℂˣ, χ = (η : A →* ℂˣ).comp (⊤ : Subgroup A).subtype := by
  let ρ := Representation.rightRegular ℂ A ℂ
  let W := ρ.cyclicSubrepresentation f
  have : FiniteDimensional ℂ W.toSubmodule := hfin.finiteDimensional_cyclicSubrepresentation
  have : Nontrivial W.toSubmodule :=
    ⟨⟨f, ρ.mem_cyclicSubrepresentation_self f⟩, 0, fun h ↦ h0 (congrArg Subtype.val h)⟩
  -- The translates of `f` have a joint eigenvector `v`, whose character `η` must be `χ`.
  obtain ⟨η, ⟨v, hvW⟩, hv0, hv⟩ :=
    exists_unitHom_jointEigenvector_of_pairwise_commute_of_isAlgClosed W.toRepresentation
      fun x y _ ↦ (Commute.all x y).map _
  have hv0 : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  have hv (y x : A) : v (x * y) = η y * v x := by
    simpa [ρ] using congrFun (congrArg Subtype.val (hv y)) x
  have hvS : v ∈ Submodule.span ℂ (Set.range fun y ↦ ρ y f) := by
    rwa [ρ.toSubmodule_cyclicSubrepresentation] at hvW
  have hvχ : HasGeneralizedCentralCharacter ⊤ χ v := by
    refine mem_generalizedCentralCharacterSubmodule.1 <|
      Submodule.span_le.2 (Set.range_subset_iff.2 fun y ↦ ?_) hvS
    rw [SetLike.mem_coe, mem_generalizedCentralCharacterSubmodule]
    convert hf.rightTranslate (fun z _ ↦ Subgroup.mem_center_iff.2 fun g ↦ mul_comm g z) y using 1
    ext x
    simp [ρ]
  have hχ : χ = η.comp (⊤ : Subgroup A).subtype := hvχ.character_unique_of_nonzero
    (hasCentralCharacter_iff.2 fun z g ↦ hv z g).hasGeneralizedCentralCharacter hv0
  have hvc : Continuous v := continuous_of_mem_span_rightRegular hc hvS
  have hv1 : v 1 ≠ 0 := fun h ↦ hv0 (funext fun y ↦ by simpa [h] using hv y 1)
  have hη : Continuous η := Units.isEmbedding_val₀.continuous_iff.2 <|
    (hvc.div_const (v 1)).congr fun y ↦ by
      rw [div_eq_iff hv1, Function.comp_apply, ← hv, one_mul]
  exact ⟨⟨η, hη⟩, hχ⟩

/-- Let `f` be a continuous function with a generalized central character for the whole commutative
group `A`, whose translates span a finite-dimensional space. Then `f` is the product of a continuous
character and a polynomial in `ℓ`. -/
private theorem HasGeneralizedCentralCharacter.mem_range_exponentialPolynomial
    [SeparatelyContinuousMul A] (hℓ : ∀ x y, ℓ (x * y) = ℓ x + ℓ y) (hq : IsQuotientMap ℓ)
    (hK : IsCompact (ℓ ⁻¹' {0})) {f : A → ℂ} {χ : (⊤ : Subgroup A) →* ℂˣ}
    (hf : HasGeneralizedCentralCharacter ⊤ χ f) (hc : Continuous f)
    (hfin : (Representation.rightRegular ℂ A ℂ).IsGFinite f) :
    f ∈ LinearMap.range (exponentialPolynomial ℓ) := by
  by_cases h0 : f = 0
  · exact h0 ▸ zero_mem _
  obtain ⟨η, rfl⟩ := hf.exists_continuousMonoidHom_eq hc hfin h0
  -- Divide by `η`.
  have hg := hf.mul (hasCentralCharacter_val ⊤ (η : A →* ℂˣ)⁻¹).hasGeneralizedCentralCharacter
  rw [show (η : A →* ℂˣ).comp (⊤ : Subgroup A).subtype *
    (η : A →* ℂˣ)⁻¹.comp (⊤ : Subgroup A).subtype = 1 by ext; simp] at hg
  obtain ⟨P, hP⟩ := hg.exists_eq_eval
    (hc.mul (Units.continuous_val.comp η.continuous.inv)) hℓ hq hK
  refine ⟨.single η P, funext fun a ↦ ?_⟩
  have ha := hP a
  rw [Pi.mul_apply, inv_apply, Units.val_inv_eq_inv_val, ← div_eq_mul_inv,
    div_eq_iff (Units.ne_zero _), mul_comm] at ha
  simp only [ha, exponentialPolynomial_single, MonoidHom.coe_ofClass]

/-- **Translation-finite functions are exponential polynomials.** Let `A` be a commutative
topological group and `ℓ` an additive character of `A` with values in `ℝ` that is a quotient map
with compact kernel. Then the continuous functions on `A` whose translates span a finite-dimensional
space are exactly the finite sums `∑ χ * P_χ(ℓ)` with continuous characters `χ` and polynomials
`P_χ`. -/
theorem mem_range_exponentialPolynomial_iff [SeparatelyContinuousMul A]
    (hℓ : ∀ x y, ℓ (x * y) = ℓ x + ℓ y) (hq : IsQuotientMap ℓ) (hK : IsCompact (ℓ ⁻¹' {0}))
    {f : A → ℂ} : f ∈ LinearMap.range (exponentialPolynomial ℓ) ↔
      Continuous f ∧ (Representation.rightRegular ℂ A ℂ).IsGFinite f := by
  refine ⟨?_, fun ⟨hc, hfin⟩ ↦ ?_⟩
  · rintro ⟨c, rfl⟩
    exact ⟨continuous_exponentialPolynomial hq.continuous c, isGFinite_exponentialPolynomial hℓ c⟩
  obtain ⟨F, hF, hs⟩ := exists_finsupp_hasGeneralizedCentralCharacter
    (hfin.comp (⊤ : Subgroup A).subtype)
  refine hs ▸ sum_mem fun χ _ ↦ ?_
  have hmem := Submodule.span_mono (Set.range_comp_subset_range (⊤ : Subgroup A).subtype
    fun y ↦ Representation.rightRegular ℂ A ℂ y f) (hF χ).2
  exact (hF χ).1.mem_range_exponentialPolynomial hℓ hq hK
    (continuous_of_mem_span_rightRegular hc hmem) <| (Representation.mem_gFiniteSubmodule _).1 <|
      Submodule.span_le.2 (Set.range_subset_iff.2 fun y ↦
        (Representation.mem_gFiniteSubmodule _).2 (hfin.apply y)) hmem

end CommGroup

end TauCeti
