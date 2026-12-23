/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Grading
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
import Mathlib.Algebra.Polynomial.Eval.Degree
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.LinearAlgebra.SymmetricAlgebra.GradedMap
import TauCeti.RingTheory.GradedAlgebra.Homogenization

/-!
# The ideal of relations of a linear system in a field

Let `F` be a `k`-algebra and `V` a `k`-submodule of `F`. The ideal of relations
`V.relationIdeal` of the symmetric algebra `Sym V` is the kernel of the evaluation
`Sym V → F[X]` sending `s ∈ V` to `s X`: its forms are the polynomial expressions in the elements
of `V` that vanish in `F`. The variable `X` records the degree, so this ideal is homogeneous
(`Submodule.isHomogeneous_relationIdeal`), and a form of degree `n` lies in it exactly when its
value in `F` vanishes (`Submodule.mem_relationIdeal_iff_of_mem_homogeneousSubmodule`).

Geometrically, let `F` be the function field of a variety over a field `k` and `V` a nonzero
finite-dimensional linear system. Then `V` defines a rational map from the variety to
`Proj (Sym V)`, the projective space of lines in the dual `V*`, sending a point `x` to the line
of the functional `s ↦ s(x)`. For a basis `s₀, …, sₙ` of `V`, the forms of `V.relationIdeal`
are the `P` with `P(s₀, …, sₙ) = 0`, and they make up the homogeneous ideal of the closure of the
image of this rational map; the ideal does not distinguish the image from its closure.

A linear automorphism `g` of `V` induces the graded automorphism `Sym g` of `Sym V`, and hence a
projective transformation of `Proj (Sym V)`. This is the dual action of `g` on lines of `V*`; it
has the same kernel, the nonzero scalars, as the action of `g` on lines of `V`. That the
transformation preserves the closure of the image is expressed by `Sym g` carrying
`V.relationIdeal` onto itself. This file shows that, when `F` and `k` are fields and the ratios
`s / t` of the elements of `V` by a nonzero `t ∈ V` generate `F`, the linear automorphisms
preserving the relations are exactly the twisted field automorphisms: there are a
`k`-automorphism `σ` of `F` and a `c ∈ F` with `g s = c σ(s)` for every `s ∈ V`
(`Submodule.comap_map_relationIdeal_eq_iff`). The automorphism `σ` sends `s / t` to
`g s / g t`; that it is well defined is the content of the theorem, and comes from homogenizing
polynomial relations among the ratios.

Here `c ≠ 0` and `c σ(V) = V`. A projective identification with the field automorphisms admitting
such a twist additionally requires every nonzero multiplier `c` with `cV = V` to be a nonzero
`k`-scalar. This holds for nonzero finite-dimensional `V` when `k` is integrally closed in `F`.
The function-field applications, including the identification for large pluricanonical systems,
are in `TauCeti.FieldTheory.FunctionField.Automorphism.ProjectiveStabilizer`.

## Main declarations

* `Submodule.relationIdeal`: the ideal of relations of `V` in `Sym V`.
* `Submodule.isHomogeneous_relationIdeal`: the ideal of relations is homogeneous.
* `Submodule.mem_relationIdeal_iff_of_mem_homogeneousSubmodule`: a form of degree `n` is a
  relation exactly when its value vanishes.
* `Submodule.comap_map_relationIdeal_eq_of_forall_eq_mul`: twisted field automorphisms preserve
  the relations.
* `Submodule.exists_algEquiv_of_comap_map_relationIdeal_eq`: conversely, a linear automorphism
  preserving the relations of a generating `V` is a twisted field automorphism.
* `Submodule.comap_map_relationIdeal_eq_iff`: the characterization.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §2, second lemma, where the automorphisms of a curve are realized as the projective
  transformations preserving its image.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section I.2, for the homogeneous
  ideal of a projective variety.
-/

public section

open Polynomial

namespace Submodule

section CommSemiring

variable {k F : Type*} [CommSemiring k] [CommSemiring F] [Algebra k F] (V : Submodule k F)

/-- The evaluation `Sym V → F[X]` sending `s ∈ V` to `s X`. A form of degree `n` is sent to its
value times `Xⁿ`. -/
noncomputable def relationEval : SymmetricAlgebra k V →ₐ[k] F[X] :=
  SymmetricAlgebra.lift ((monomial 1).restrictScalars k ∘ₗ V.subtype)

/-- The evaluation `Sym V → F[X]` is the lift of `s ↦ s X`. -/
theorem relationEval_def :
    V.relationEval = SymmetricAlgebra.lift ((monomial 1).restrictScalars k ∘ₗ V.subtype) :=
  (rfl)

/-- The evaluation `Sym V → F[X]` sends the generator of `s ∈ V` to `s X`. -/
@[simp]
theorem relationEval_ι (s : V) :
    V.relationEval (SymmetricAlgebra.ι k V s) = C (s : F) * X := by
  simp [relationEval, C_mul_X_eq_monomial]

/-- On a form of degree `n`, the evaluation `Sym V → F[X]` is the value of the form in `F` times
`Xⁿ`. -/
theorem relationEval_of_mem_homogeneousSubmodule {n : ℕ} {a : SymmetricAlgebra k V}
    (ha : a ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k V n) :
    V.relationEval a = C (SymmetricAlgebra.lift V.subtype a) * X ^ n := by
  rw [AlgHom.apply_eq_pow_mul_of_forall_ι_eq
    ((IsScalarTower.toAlgHom k F F[X]).comp (SymmetricAlgebra.lift V.subtype)) V.relationEval X
    (fun s ↦ by rw [relationEval_ι]; simp [X_mul_C]) ha]
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', algebraMap_eq]
  exact mul_comm _ _

/-- The **ideal of relations** of a submodule `V` of `F`: the ideal of `Sym V` consisting of the
polynomial expressions in the elements of `V` that vanish in `F`, defined as the kernel of the
evaluation `s ↦ s X` into `F[X]`. It is homogeneous (`isHomogeneous_relationIdeal`). When `F` is
the function field of a variety and `V` is a nonzero finite-dimensional linear system, it is the
homogeneous ideal of the closure of the image of the rational map to `Proj (Sym V)`. -/
noncomputable def relationIdeal : Ideal (SymmetricAlgebra k V) :=
  RingHom.ker (V.relationEval : SymmetricAlgebra k V →+* F[X])

/-- The ideal of relations is the kernel of the evaluation `Sym V → F[X]`. -/
theorem relationIdeal_def :
    V.relationIdeal = RingHom.ker (V.relationEval : SymmetricAlgebra k V →+* F[X]) :=
  (rfl)

/-- An element of `Sym V` is a relation of `V` exactly when its evaluation in `F[X]` vanishes. -/
theorem mem_relationIdeal_iff {a : SymmetricAlgebra k V} :
    a ∈ V.relationIdeal ↔ V.relationEval a = 0 :=
  RingHom.mem_ker

/-- A form of degree `n` is a relation of `V` exactly when its value in `F` vanishes. -/
theorem mem_relationIdeal_iff_of_mem_homogeneousSubmodule {n : ℕ} {a : SymmetricAlgebra k V}
    (ha : a ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k V n) :
    a ∈ V.relationIdeal ↔ SymmetricAlgebra.lift V.subtype a = 0 := by
  rw [mem_relationIdeal_iff, relationEval_of_mem_homogeneousSubmodule V ha,
    C_mul_X_pow_eq_monomial, monomial_eq_zero_iff]

/-- The ideal of relations is homogeneous: the homogeneous components of a relation are
relations. -/
theorem isHomogeneous_relationIdeal :
    Ideal.IsHomogeneous (TauCeti.SymmetricAlgebra.homogeneousSubmodule k V) V.relationIdeal := by
  classical
  intro n a ha
  rw [mem_relationIdeal_iff_of_mem_homogeneousSubmodule V (SetLike.coe_mem _)]
  -- the `n`-th coefficient of the evaluation of `a` is the value of its degree `n` component
  have hsum := congrArg (fun p : F[X] ↦ p.coeff n) ((mem_relationIdeal_iff V).mp ha)
  rw [← DirectSum.sum_support_decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule k V) a,
    map_sum, finsetSum_coeff] at hsum
  simp only [relationEval_of_mem_homogeneousSubmodule V (SetLike.coe_mem _), coeff_C_mul,
    coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Polynomial.coeff_zero] at hsum
  split_ifs at hsum with h
  · exact hsum
  · rw [DFinsupp.notMem_support_iff.mp h, ZeroMemClass.coe_zero, map_zero]

end CommSemiring

section Field

variable {k F : Type*} [CommSemiring k] [Field F] [Algebra k F] (V : Submodule k F)

/-- **Twisted field automorphisms preserve the relations.** If a linear map `g` of `V` is
`s ↦ c σ(s)` for a field embedding `σ` and a nonzero `c`, then `Sym g` maps a form into the
ideal of relations exactly when the form is a relation. -/
theorem comap_map_relationIdeal_eq_of_forall_eq_mul (g : V →ₗ[k] V) (σ : F →ₐ[k] F) {c : F}
    (hc : c ≠ 0) (h : ∀ s : V, (g s : F) = c * σ s) :
    V.relationIdeal.comap (SymmetricAlgebra.map k g) = V.relationIdeal := by
  -- `Θ` applies `σ` to the coefficients and substitutes `c X` for `X`.
  let Θ : F[X] →ₐ[k] F[X] :=
    ((aeval (C c * X)).restrictScalars k).comp (Polynomial.mapAlgHom σ)
  have hΘ : Function.Injective Θ := by
    refine (injective_iff_map_eq_zero Θ).mpr fun p hp ↦ ?_
    have hp' : (p.map (σ : F →+* F)).comp (C c * X) = 0 := by
      simpa [Θ, comp_eq_aeval] using hp
    rw [comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hc)] at hp'
    exact (Polynomial.map_eq_zero_iff (RingHom.injective (σ : F →+* F))).mp hp'
  have hcomp : V.relationEval.comp (SymmetricAlgebra.map k g) = Θ.comp V.relationEval := by
    refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun s ↦ ?_)
    simp [Θ, h]
    ring
  ext a
  simp only [Ideal.mem_comap, AlgHom.coe_toRingHom, mem_relationIdeal_iff]
  rw [← AlgHom.comp_apply, hcomp, AlgHom.comp_apply, map_eq_zero_iff Θ hΘ]

end Field

section FieldExtension

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : Submodule k F} {t : F}

/-- The evaluations at `s / t` and at `g s / g t` have the same kernel when `Sym g` preserves the
relations. -/
private theorem lift_inv_smul_eq_zero_iff (ht : t ∈ V) (ht0 : t ≠ 0) (g : V ≃ₗ[k] V)
    (hg : V.relationIdeal.comap (SymmetricAlgebra.map k (g : V →ₗ[k] V)) = V.relationIdeal)
    (x : SymmetricAlgebra k V) :
    SymmetricAlgebra.lift (t⁻¹ • V.subtype) x = 0 ↔
      SymmetricAlgebra.lift ((g ⟨t, ht⟩ : F)⁻¹ • (V.subtype ∘ₗ (g : V →ₗ[k] V))) x = 0 := by
  -- homogenize `x` against `t`: a form `y` of degree `d` with the values of `x` where `t = 1`
  obtain ⟨d, y, hy, hφ⟩ := TauCeti.GradedAlgebra.exists_mem_grade_and_forall_map_eq_of_mem_one
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule k V)
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k V ⟨t, ht⟩) x
  have hyw (w : V →ₗ[k] F) (hw : w ⟨t, ht⟩ ≠ 0) : SymmetricAlgebra.lift w y =
      w ⟨t, ht⟩ ^ d * SymmetricAlgebra.lift ((w ⟨t, ht⟩)⁻¹ • w) x := by
    rw [AlgHom.apply_eq_pow_mul_of_forall_ι_eq (SymmetricAlgebra.lift ((w ⟨t, ht⟩)⁻¹ • w))
      (SymmetricAlgebra.lift w) (w ⟨t, ht⟩) (fun s ↦ by simp [mul_inv_cancel_left₀ hw]) hy]
    congr 1
    exact hφ (SymmetricAlgebra.lift ((w ⟨t, ht⟩)⁻¹ • w) : SymmetricAlgebra k V →+* F)
      (by simp [hw])
  have hgt : (g ⟨t, ht⟩ : F) ≠ 0 := by
    simpa using g.injective.ne (show (⟨t, ht⟩ : V) ≠ 0 by simpa using ht0)
  have h₁ := hyw V.subtype ht0
  have h₂ := hyw (V.subtype ∘ₗ (g : V →ₗ[k] V)) hgt
  have hmem := (mem_relationIdeal_iff_of_mem_homogeneousSubmodule V hy).symm
  have hmem' := (mem_relationIdeal_iff_of_mem_homogeneousSubmodule V
    (by simpa using Graded.map_mem (SymmetricAlgebra.gradedMap k (g : V →ₗ[k] V)) hy)).symm
  have hcomap : SymmetricAlgebra.map k (g : V →ₗ[k] V) y ∈ V.relationIdeal ↔
      y ∈ V.relationIdeal := by
    conv_rhs => rw [← hg]
    exact Ideal.mem_comap.symm
  rw [SymmetricAlgebra.lift_map_apply, hcomap] at hmem'
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    subtype_apply] at h₁ h₂
  rw [← mul_eq_zero_iff_left (pow_ne_zero d ht0), ← h₁, hmem, ← hmem', h₂,
    mul_eq_zero_iff_left (pow_ne_zero d hgt)]

/-- If `Sym g` preserves the relations of a generating `V`, then `s / t ↦ g s / g t` extends to
a `k`-algebra endomorphism of `F`. -/
private theorem exists_algHom_div_eq (ht : t ∈ V) (ht0 : t ≠ 0)
    (hgen : IntermediateField.adjoin k ((· / t) '' (V : Set F)) = ⊤) (g : V ≃ₗ[k] V)
    (hg : V.relationIdeal.comap (SymmetricAlgebra.map k (g : V →ₗ[k] V)) = V.relationIdeal) :
    ∃ σ : F →ₐ[k] F, ∀ s : V, σ ((s : F) / t) = g s / g ⟨t, ht⟩ := by
  -- the evaluations at the ratios `s / t` and `g s / g t` have the same kernel
  set φ : SymmetricAlgebra k V →ₐ[k] F := SymmetricAlgebra.lift (t⁻¹ • V.subtype)
  set φ' : SymmetricAlgebra k V →ₐ[k] F :=
    SymmetricAlgebra.lift ((g ⟨t, ht⟩ : F)⁻¹ • (V.subtype ∘ₗ (g : V →ₗ[k] V)))
  have hker (x : SymmetricAlgebra k V) : φ x = 0 ↔ φ' x = 0 :=
    lift_inv_smul_eq_zero_iff ht ht0 g hg x
  -- so `φ'` factors injectively through the range of `φ`
  let τ : φ.range →ₐ[k] F := φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective φ'
    fun x hx ↦ by
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← hker]
      simpa [AlgHom.ker_rangeRestrict] using hx
  have hτ (x : SymmetricAlgebra k V) : τ (φ.rangeRestrict x) = φ' x :=
    AlgHom.liftOfSurjective_apply _ _ _ _ x
  have hτinj : Function.Injective τ := by
    refine (injective_iff_map_eq_zero τ).mpr fun b hb ↦ ?_
    obtain ⟨x, rfl⟩ := φ.rangeRestrict_surjective b
    rw [hτ, ← hker] at hb
    exact Subtype.ext (by rwa [AlgHom.coe_codRestrict])
  -- the range of `φ` contains the ratios `s / t`, so its fraction field is `F`
  have hdiv (s : V) : (s : F) / t = φ (SymmetricAlgebra.ι k V s) := by
    simp [φ, div_eq_inv_mul]
  have hrange : IntermediateField.adjoin k (φ.range : Set F) = ⊤ :=
    top_le_iff.mp (hgen.ge.trans (IntermediateField.adjoin.mono k _ _
      (by rintro _ ⟨s, hs, rfl⟩; exact ⟨_, (hdiv ⟨s, hs⟩).symm⟩)))
  have : IsFractionRing φ.range F := by
    have h :=
      TauCeti.IntermediateField.isFractionRing_algebra_adjoin_of_adjoin_eq_top (A := k) hrange
    rwa [Algebra.adjoin_eq] at h
  refine ⟨IsFractionRing.liftAlgHom (K := F) hτinj, fun s ↦ ?_⟩
  have hφ : algebraMap φ.range F (φ.rangeRestrict (SymmetricAlgebra.ι k V s)) =
      φ (SymmetricAlgebra.ι k V s) := by
    rw [Subalgebra.algebraMap_apply, AlgHom.coe_codRestrict]
  rw [hdiv, ← hφ, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hτ]
  simp [φ', div_eq_inv_mul]

/-- **Linear automorphisms preserving the relations are twisted field automorphisms.** Let `V` be
a `k`-subspace of `F` and `t ∈ V` nonzero, such that the ratios `s / t`, `s ∈ V`, generate `F`
over `k`. If a linear automorphism `g` of `V` induces a map `Sym g` carrying the ideal of
relations of `V` onto itself, then there are a `k`-automorphism `σ` of `F` and `c ∈ F` with
`g s = c σ(s)` for every `s ∈ V`. -/
theorem exists_algEquiv_of_comap_map_relationIdeal_eq (ht : t ∈ V) (ht0 : t ≠ 0)
    (hgen : IntermediateField.adjoin k ((· / t) '' (V : Set F)) = ⊤) (g : V ≃ₗ[k] V)
    (hg : V.relationIdeal.comap (SymmetricAlgebra.map k (g : V →ₗ[k] V)) = V.relationIdeal) :
    ∃ σ : F ≃ₐ[k] F, ∃ c : F, ∀ s : V, (g s : F) = c * σ s := by
  obtain ⟨σ, hσ⟩ := exists_algHom_div_eq ht ht0 hgen g hg
  set u : F := (g ⟨t, ht⟩ : F)
  have hu : u ≠ 0 := by
    simpa [u] using g.injective.ne (show (⟨t, ht⟩ : V) ≠ 0 by simpa using ht0)
  -- `σ` is onto, since its image contains every ratio `s / t`
  have hsurj : Function.Surjective σ := by
    have hle : IntermediateField.adjoin k ((· / t) '' (V : Set F)) ≤ σ.fieldRange := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨s', hs'⟩ := g.surjective ⟨s, hs⟩
      obtain ⟨t', ht'⟩ := g.surjective ⟨t, ht⟩
      simp only [SetLike.mem_coe, AlgHom.mem_fieldRange]
      refine ⟨((s' : F) / t) / ((t' : F) / t), ?_⟩
      rw [map_div₀, hσ, hσ, hs', ht', div_div_div_cancel_right₀ hu]
    rw [hgen] at hle
    exact fun z ↦ AlgHom.mem_fieldRange.mp (hle IntermediateField.mem_top)
  have hσt : σ t ≠ 0 := (map_ne_zero σ).mpr ht0
  have hbij : Function.Bijective σ := ⟨σ.toRingHom.injective, hsurj⟩
  refine ⟨AlgEquiv.ofBijective σ hbij, u / σ t, fun s ↦ ?_⟩
  have h := hσ s
  rw [map_div₀, div_eq_div_iff hσt hu] at h
  rw [AlgEquiv.ofBijective_apply σ hbij, div_mul_eq_mul_div, eq_div_iff hσt]
  linear_combination -h

/-- **Characterization of the linear automorphisms preserving the relations.** Let `V` be a
`k`-subspace of `F` and `t ∈ V` nonzero, such that the ratios `s / t`, `s ∈ V`, generate `F`
over `k`. A linear automorphism `g` of `V` induces a map `Sym g` carrying the ideal of relations
of `V` onto itself exactly when `g` is `s ↦ c σ(s)` for a `k`-automorphism `σ` of `F` and some
`c ∈ F`. Here `c ≠ 0` and the twisted map satisfies `c σ(V) = V`. Identifying the projective
stabilizer with the field automorphisms admitting such a twist additionally requires that every
nonzero multiplier preserving `V` be a nonzero `k`-scalar. -/
theorem comap_map_relationIdeal_eq_iff (ht : t ∈ V) (ht0 : t ≠ 0)
    (hgen : IntermediateField.adjoin k ((· / t) '' (V : Set F)) = ⊤) (g : V ≃ₗ[k] V) :
    V.relationIdeal.comap (SymmetricAlgebra.map k (g : V →ₗ[k] V)) = V.relationIdeal ↔
      ∃ σ : F ≃ₐ[k] F, ∃ c : F, ∀ s : V, (g s : F) = c * σ s := by
  refine ⟨exists_algEquiv_of_comap_map_relationIdeal_eq ht ht0 hgen g, ?_⟩
  rintro ⟨σ, c, h⟩
  have hc : c ≠ 0 := by
    rintro rfl
    have h0 := h ⟨t, ht⟩
    rw [zero_mul, ZeroMemClass.coe_eq_zero, LinearEquiv.map_eq_zero_iff] at h0
    exact ht0 (congrArg Subtype.val h0)
  exact V.comap_map_relationIdeal_eq_of_forall_eq_mul g σ.toAlgHom hc h

end FieldExtension

end Submodule
