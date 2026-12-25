/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.Bott.Periodicity
public import TauCeti.Analysis.CStarAlgebra.Cone.MappingCone.Extension
public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.ExponentialMap.Basic
import TauCeti.Analysis.CStarAlgebra.Cone.MappingCone.Exact
import TauCeti.Analysis.CStarAlgebra.Cone.MappingCone.KTheory
import TauCeti.Analysis.CStarAlgebra.Projection.KZero.IndexMap.Exact
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.Matrix.Idempotent.Basic

/-!
# The six-term exact sequence of an extension

Let `0 → J → A → Q → 0` be an extension of C⋆-algebras, given by an injective star homomorphism
`ι : J → A` and a surjective star homomorphism `π : A → Q` with `Function.Exact ι π`. Its `K`-groups
form a cyclic sequence

`K₀(J) → K₀(A) → K₀(Q) → K₁(J) → K₁(A) → K₁(Q) → K₀(J)`

whose boundary maps are the exponential map `δ₀ : K₀(Q) → K₁(J)`
(`TauCeti.UnitizationKZero.exponentialMap`) and the index map `δ₁ : K₁(Q) → K₀(J)`
(`TauCeti.UnitizationKOne.indexMap`). This file proves exactness at the two ends of `δ₀`, the groups
`K₀(Q)` and `K₁(J)`. Together with

* `TauCeti.UnitizationKZero.range_map_eq_ker_map`, exactness at `K₀(A)`,
* `TauCeti.UnitizationKOne.range_map_eq_ker_map`, exactness at `K₁(A)`,
* `TauCeti.UnitizationKOne.range_map_eq_ker_indexMap`, exactness at `K₁(Q)`, and
* `TauCeti.UnitizationKOne.range_indexMap_eq_ker_map`, exactness at `K₀(J)`,

the sequence is exact at all six positions.

## The proof

Let `C_ι` be the mapping cone of `ι`, with its homomorphisms `(j, f) ↦ j` to `J` and
`(j, f) ↦ π ∘ f` to the suspension `SQ`. The second one induces an isomorphism on `K₁`, since it is
surjective with contractible kernel. The exponential map is the composite

`K₀(Q) ≃ K₁(SQ) ≃ K₁(C_ι) → K₁(J)`

of the Bott isomorphism, the inverse of this isomorphism and the map induced by `C_ι → J`
(`TauCeti.UnitizationKZero.exponentialMap_bottEquiv_symm_map_toSuspension`). Indeed, let `x` be a
lift to `A⁺` of a projection `e` over `Q⁺` with scalar part `p`. The path
`exp (2πi t x) exp (-2πi t p)` from `1` to `exp (2πi x)` defines an invertible matrix over `C_ι⁺`,
and it lifts the Bott loop of `e`. Exactness at `K₁(J)` and at `K₀(Q)` then follows from the exact
sequence `K₁(SA) → K₁(C_ι) → K₁(J) → K₁(A)` of the mapping cone, and Bott periodicity for `A` and
`Q`.

## Main results

* `TauCeti.UnitizationKZero.range_map_eq_ker_exponentialMap`: exactness at `K₀(Q)`.
* `TauCeti.UnitizationKZero.range_exponentialMap_eq_ker_map`: exactness at `K₁(J)`.
* `TauCeti.UnitizationKZero.exponentialEquiv`: the exponential map is an isomorphism
  `K₀(Q) ≃ K₁(J)` when the `K`-groups of `A` vanish.
* `TauCeti.UnitizationKZero.map_bijective_of_subsingleton_ideal`,
  `TauCeti.UnitizationKZero.map_bijective_of_subsingleton_quotient`, and the versions for `K₁` in
  `TauCeti.UnitizationKOne`: when the `K`-groups of `J` or of `Q` vanish, the other two algebras
  have the same `K`-groups.
* `TauCeti.CStarMappingCone.unitizationKZero_map_toSuspension_bijective`,
  `TauCeti.CStarMappingCone.unitizationKOne_map_toSuspension_bijective`: the mapping cone of `ι` has
  the `K`-groups of the suspension of `Q`.

## References

* M. Rørdam, F. Larsen and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*,
  Cambridge University Press (2000), Theorem 12.1.2.
* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), Theorem 9.3.1.
-/

public section

open Algebra Matrix NormedSpace Set unitInterval

namespace TauCeti

variable {J A Q : Type*} [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra Q] {ι : J →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] Q}

namespace UnitizationKZero

section Path

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `TauCeti.exp_smul_eq_bottLoop` for matrices over `A⁺`, with their entrywise topology. -/
private theorem exp_smul_matrix_eq_bottLoop {p : Matrix n n (Unitization ℂ A)}
    (hp : IsIdempotentElem p) (t : ℝ) :
    exp ((2 * Real.pi * Complex.I * t) • p) = bottLoop p t := by
  open scoped Matrix.Norms.Operator in exact exp_smul_eq_bottLoop hp t

/-- The unitization of a star homomorphism `φ` maps the product of exponentials
`exp (2πi t x) exp (-2πi t p)` to the one for the images of `x` and `p`; for idempotent images it is
`f_{φ(x)}(t) f_{φ(p)}(-t)`, where `f` is the positive Bott loop. -/
private theorem map_exp_mul_exp {B : Type*} [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B)
    {x p : Matrix n n (Unitization ℂ A)} (hx : IsIdempotentElem (x.map (Unitization.starMap φ)))
    (hp : IsIdempotentElem (p.map (Unitization.starMap φ))) (t : ℝ) :
    (exp ((2 * Real.pi * Complex.I * t) • x) *
        exp ((2 * Real.pi * Complex.I * ↑(-t)) • p)).map (Unitization.starMap φ) =
      bottLoop (x.map (Unitization.starMap φ)) t *
        bottLoop (p.map (Unitization.starMap φ)) (-t) := by
  let +nondep : NormedAlgebra ℚ (Unitization ℂ A) := .restrictScalars ℚ ℂ _
  rw [Matrix.map_mul, ← exp_smul_matrix_eq_bottLoop hx, ← exp_smul_matrix_eq_bottLoop hp,
    ← Matrix.map_smul _ _ fun a ↦ map_smul (Unitization.starMap φ) _ a,
    ← Matrix.map_smul _ _ fun a ↦ map_smul (Unitization.starMap φ) _ a,
    Matrix.exp_map (Unitization.starMap φ) (Unitization.continuous_starMap φ),
    Matrix.exp_map (Unitization.starMap φ) (Unitization.continuous_starMap φ)]

/-- **A path lifting the Bott loop.** Let `x` be a matrix over `A⁺` lifting an idempotent `e` over
`Q⁺` with scalar part `p`. Then `t ↦ exp (2πi t x) exp (-2πi t p)` is a path of invertible matrices
over `A⁺` with scalar part `1` from `1` to `exp (2πi x)`, and it lifts the loop `f_e f_p⋆` defining
the Bott map. -/
private theorem exists_path {e : Matrix n n (Unitization ℂ Q)} (he : IsIdempotentElem e)
    {x : Matrix n n (Unitization ℂ A)} (hx : x.map (Unitization.starMap π) = e) :
    ∃ γ : C(I, GL n (Unitization ℂ A)), γ 0 = 1 ∧ (∀ t, γ t ∈ unitizationGLFstOne ℂ A n) ∧
      (γ 1 : Matrix n n (Unitization ℂ A)) = exp ((2 * Real.pi * Complex.I) • x) ∧
      ∀ t, (γ t : Matrix n n (Unitization ℂ A)).map (Unitization.starMap π) =
        bottLoop e t * bottLoop (e.map (Unitization.starMap (0 : Q →⋆ₙₐ[ℂ] Q))) (-t) := by
  -- The scalar part `p` of `x`, as a matrix over `A⁺`.
  set p := x.map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A)) with hp
  have hpp : p.map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A)) = p := by
    ext i j : 1
    simp [hp]
  have hpπ : p.map (Unitization.starMap π) = e.map (Unitization.starMap (0 : Q →⋆ₙₐ[ℂ] Q)) := by
    ext i j : 1
    simp [hp, ← hx]
  have hpi : IsIdempotentElem p := by
    have h : p = e.map (Unitization.starMap (0 : Q →⋆ₙₐ[ℂ] A)) := by
      ext i j : 1
      simp [hp, ← hx]
    exact h ▸ he.matrix_map (Unitization.starMap (0 : Q →⋆ₙₐ[ℂ] A))
  open scoped Matrix.Norms.Operator in
  let _ : NormedAlgebra ℚ (Matrix n n (Unitization ℂ A)) := normedAlgebraRatOfReal
  open scoped Matrix.Norms.Operator in
  let γ : C(I, GL n (Unitization ℂ A)) :=
    ⟨fun t ↦ expUnit ((2 * Real.pi * Complex.I * (t : ℝ)) • x) *
      expUnit ((2 * Real.pi * Complex.I * ↑(-(t : ℝ))) • p),
      (continuous_expUnit.comp (by fun_prop)).mul (continuous_expUnit.comp (by fun_prop))⟩
  have hγ (t : I) : (γ t : Matrix n n (Unitization ℂ A)) =
      exp ((2 * Real.pi * Complex.I * (t : ℝ)) • x) *
        exp ((2 * Real.pi * Complex.I * ↑(-(t : ℝ))) • p) :=
    congrArg₂ (· * ·) (expUnit_coe _) (expUnit_coe _)
  refine ⟨γ, Units.ext ?_, fun t ↦ ?_, ?_, fun t ↦ ?_⟩
  · simp [hγ]
  · -- The scalar part of `γ t` is `f_p(t) f_p(-t) = 1`.
    have h1 : (γ t : Matrix n n (Unitization ℂ A)).map
        (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A)) = 1 := by
      rw [hγ, map_exp_mul_exp 0 (hp ▸ hpi) (hpp.symm ▸ hpi), hpp, ← hp,
        bottLoop_mul_bottLoop_neg hpi]
    refine mem_unitizationGLFstOne_iff_unitizationGLFst.2 (Units.ext (Matrix.ext fun i j ↦ ?_))
    simpa [Matrix.one_apply, apply_ite] using congrArg (·.fst) (congr_fun₂ h1 i j)
  · -- `exp (-2πi p) = f_p(-1) = 1`.
    have h1 : exp ((2 * Real.pi * Complex.I * ↑(-(1 : ℝ))) • p) = 1 := by
      rw [exp_smul_matrix_eq_bottLoop hpi]
      simpa using (bottLoop_add_one p (-1)).symm
    rw [hγ, Icc.coe_one, h1, mul_one, Complex.ofReal_one, mul_one]
  · rw [hγ, map_exp_mul_exp π (by rwa [hx])
      (hpπ ▸ he.matrix_map (Unitization.starMap (0 : Q →⋆ₙₐ[ℂ] Q))), hx, hpπ]

end Path

/-- **The exponential map and the mapping cone.** For every class `x` of `K₀(Q)` there is a class of
`K₁(C_ι)` which maps to the Bott class of `x` in `K₁(SQ)` and to `δ₀(x)` in `K₁(J)`. -/
private theorem exists_map_toSuspension_eq_and_map_fstHom_eq (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (h : Function.Exact ι π) (h0 : π.comp ι = 0)
    (x : UnitizationKZero ℂ Q) :
    ∃ y : UnitizationKOne ℂ (CStarMappingCone ι),
      UnitizationKOne.map (CStarMappingCone.toSuspension ι π h0) y = (bott x).toMul ∧
        UnitizationKOne.map (CStarPullback.fstHom ι CStarCone.evalOne) y =
          (exponentialMap ι π hι hπ h x).toMul := by
  obtain ⟨k, e, he, l, hx⟩ := ProjectionKZero.exists_eq_sub_one x.val
  obtain ⟨a, ha⟩ := Matrix.map_surjective (Unitization.starMap_surjective hπ) e
  obtain ⟨u, hu⟩ := exists_units_map_starMap_eq_exp hι (fun a ↦ (h a).1)
    (ha.symm ▸ he.isIdempotentElem)
  obtain ⟨γ, hγ0, hγ, hγ1, hγπ⟩ := exists_path he.isIdempotentElem ha
  obtain ⟨w, hwu, hwγ⟩ := CStarMappingCone.exists_units_map_eq (φ := ι) (u := u) γ hγ0 hγ
    (hγ1.trans hu.symm)
  refine ⟨UnitizationKOne.equivStableComponentGroup.symm (StableComponentGroup.mk _ k w), ?_, ?_⟩
  · ext
    have h1 : (1 : Matrix (Fin l) (Fin l) (Unitization ℂ Q)) =
        (1 : Matrix (Fin l) (Fin l) ℂ).map (algebraMap ℂ (Unitization ℂ Q)) := by simp
    rw [UnitizationKOne.coe_map, UnitizationKOne.coe_equivStableComponentGroup_symm_apply,
      StableComponentGroup.map_mk, coe_toMul_bott_of_coe_eq_sub he (l := l) (q := 1) ?_ ?_]
    rotate_left
    · exact h1 ▸ .one _
    · simpa only [← h1] using hx
    congr 1
    -- Compare the values at every `t` in `(0, 1)`.
    have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
    refine Units.ext (Matrix.ext fun i j ↦ ZeroAtInftyContinuousMap.unitization_ext fun t ↦ ?_)
    have h2 := (he.suspensionBottLoop_map_eval t).trans
      (hγπ (Set.inclusion Ioo_subset_Icc_self t)).symm
    rw [← Set.inclusion_inclusion Ioo_subset_Ioc_self Ioc_subset_Icc_self, ← hwγ, Matrix.map_map,
      ← Unitization.starMap_comp_starMap_of_comp_eq (φ := CStarMappingCone.toSuspension ι π h0)
        (ψ := ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ Q t) (by ext; simp)] at h2
    exact (congr_fun₂ h2 i j).symm
  · ext
    rw [UnitizationKOne.coe_map, UnitizationKOne.coe_equivStableComponentGroup_symm_apply,
      StableComponentGroup.map_mk, coe_toMul_exponentialMap_of_coe_eq_sub hι hπ h he
        (q := .of (ProjectionMonoid.mk (1 : Matrix (Fin l) (Fin l) ℂ) (.one _))) ?_ ha hu]
    · congr 1
      exact Units.ext (by simpa using hwu)
    · rw [hx, inl_def, ProjectionKZero.map_of_mk]
      congr 3
      simp

end UnitizationKZero

namespace UnitizationKOne

/-- If `K₀(J)` and `K₁(J)` are trivial for an extension `0 → J → A → Q → 0`, then `K₁(A) → K₁(Q)` is
bijective. -/
theorem map_bijective_of_subsingleton_ideal [Subsingleton (UnitizationKZero ℂ J)]
    [Subsingleton (UnitizationKOne ℂ J)] (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) : Function.Bijective (map π) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨z, rfl⟩ : x ∈ (map ι).range := by rwa [range_map_eq_ker_map hι hπ h]
    rw [Subsingleton.elim z 1, map_one]
  · obtain ⟨x, hx⟩ : Additive.ofMul y ∈ (MonoidHom.toAdditive (map π)).range := by
      rw [range_map_eq_ker_indexMap hι hπ h, AddMonoidHom.mem_ker]
      exact Subsingleton.elim _ _
    exact ⟨x.toMul, hx⟩

end UnitizationKOne

namespace CStarMappingCone

/-- For an extension `0 → J → A → Q → 0`, the homomorphism `(j, f) ↦ π ∘ f` from the mapping cone of
`ι : J → A` to `SQ` induces a bijection on `K₁`. -/
theorem unitizationKOne_map_toSuspension_bijective (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (h : Function.Exact ι π) :
    Function.Bijective (UnitizationKOne.map
      (toSuspension ι π (NonUnitalStarAlgHom.ext h.apply_apply_eq_zero))) :=
  UnitizationKOne.map_bijective_of_subsingleton_ideal (map_injective _ Function.injective_id hι)
    (toSuspension_surjective _ hπ) (exact_map_toSuspension h)

end CStarMappingCone

namespace UnitizationKZero

/-- **The exponential map through the mapping cone.** For an extension `0 → J → A → Q → 0`, let `y`
be a class of `K₁(C_ι)`, for the mapping cone `C_ι` of `ι : J → A`. The class of `K₀(Q)` whose Bott
class is the image of `y` in `K₁(SQ)` is sent by `δ₀` to the image of `y` in `K₁(J)`. As every class
of `K₀(Q)` arises in this way from a unique `y`, this determines `δ₀`. -/
theorem exponentialMap_bottEquiv_symm_map_toSuspension (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (h : Function.Exact ι π)
    (y : UnitizationKOne ℂ (CStarMappingCone ι)) :
    exponentialMap ι π hι hπ h ((bottEquiv Q).symm (.ofMul (UnitizationKOne.map
      (CStarMappingCone.toSuspension ι π (NonUnitalStarAlgHom.ext h.apply_apply_eq_zero)) y))) =
      .ofMul (UnitizationKOne.map (CStarPullback.fstHom ι CStarCone.evalOne) y) := by
  obtain ⟨z, hz, hz'⟩ := exists_map_toSuspension_eq_and_map_fstHom_eq hι hπ h
    (NonUnitalStarAlgHom.ext h.apply_apply_eq_zero) ((bottEquiv Q).symm (.ofMul (UnitizationKOne.map
      (CStarMappingCone.toSuspension ι π (NonUnitalStarAlgHom.ext h.apply_apply_eq_zero)) y)))
  rw [bott_bottEquiv_symm_apply, toMul_ofMul] at hz
  rw [← ofMul_toMul (exponentialMap ι π hι hπ h _), ← hz',
    (CStarMappingCone.unitizationKOne_map_toSuspension_bijective hι hπ h).1 hz]

/-- **Exactness at `K₀(Q)`.** For an extension `0 → J → A → Q → 0`, the sequence
`K₀(A) → K₀(Q) → K₁(J)` of the exponential map is exact. -/
theorem range_map_eq_ker_exponentialMap (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) :
    (map π).range = (exponentialMap ι π hι hπ h).ker := by
  refine le_antisymm ((AddMonoidHom.range_le_ker_iff _ _).2
    (exponentialMap_comp_map_eq_zero hι hπ h)) fun x hx ↦ ?_
  have h0 : π.comp ι = 0 := NonUnitalStarAlgHom.ext h.apply_apply_eq_zero
  obtain ⟨y, hy, hy'⟩ := exists_map_toSuspension_eq_and_map_fstHom_eq hι hπ h h0 x
  -- `y` vanishes in `K₁(J)`, so it comes from a class `z` of `K₁(SA)`.
  obtain ⟨z, rfl⟩ : y ∈ (UnitizationKOne.map (CStarMappingCone.inr ι)).range := by
    rw [CStarMappingCone.range_unitizationKOne_map_inr_eq_ker, MonoidHom.mem_ker, hy',
      AddMonoidHom.mem_ker.1 hx, toMul_zero]
  refine ⟨(bottEquiv A).symm (.ofMul z), ?_⟩
  rw [← bottEquiv_symm_map, AddEquiv.symm_apply_eq, bottEquiv_apply, toMul_ofMul,
    ← CStarMappingCone.toSuspension_comp_inr ι π h0, UnitizationKOne.map_comp, MonoidHom.comp_apply,
    hy, ofMul_toMul]

/-- **Exactness at `K₁(J)`.** For an extension `0 → J → A → Q → 0`, the sequence
`K₀(Q) → K₁(J) → K₁(A)` of the exponential map is exact. -/
theorem range_exponentialMap_eq_ker_map (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) :
    (exponentialMap ι π hι hπ h).range = (MonoidHom.toAdditive (UnitizationKOne.map ι)).ker := by
  refine le_antisymm ((AddMonoidHom.range_le_ker_iff _ _).2
    (map_comp_exponentialMap_eq_zero hι hπ h)) fun v hv ↦ ?_
  obtain ⟨y, hy⟩ : v.toMul ∈
      (UnitizationKOne.map (CStarPullback.fstHom ι CStarCone.evalOne)).range := by
    rw [CStarMappingCone.range_unitizationKOne_map_fstHom_eq_ker]
    exact hv
  exact ⟨_, (exponentialMap_bottEquiv_symm_map_toSuspension hι hπ h y).trans (by rw [hy]; rfl)⟩

/-! ### Consequences of the six-term exact sequence -/

/-- If `K₀(A) = 0`, then the exponential map `K₀(Q) → K₁(J)` is injective. -/
theorem exponentialMap_injective [Subsingleton (UnitizationKZero ℂ A)] (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (h : Function.Exact ι π) :
    Function.Injective (exponentialMap ι π hι hπ h) :=
  (injective_iff_map_eq_zero _).2 fun x hx ↦ by
    obtain ⟨z, rfl⟩ : x ∈ (map π).range := by rwa [range_map_eq_ker_exponentialMap hι hπ h]
    rw [Subsingleton.elim z 0, _root_.map_zero]

/-- If `K₁(A) = 0`, then the exponential map `K₀(Q) → K₁(J)` is surjective. -/
theorem exponentialMap_surjective [Subsingleton (UnitizationKOne ℂ A)] (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (h : Function.Exact ι π) :
    Function.Surjective (exponentialMap ι π hι hπ h) := fun v ↦ by
  rw [← AddMonoidHom.mem_range, range_exponentialMap_eq_ker_map, AddMonoidHom.mem_ker]
  exact Subsingleton.elim (α := UnitizationKOne ℂ A) _ _

variable (ι π) in
/-- If `K₀(A) = 0` and `K₁(A) = 0`, then the exponential map is an isomorphism `K₀(Q) ≃ K₁(J)`. -/
noncomputable def exponentialEquiv [Subsingleton (UnitizationKZero ℂ A)]
    [Subsingleton (UnitizationKOne ℂ A)] (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) : UnitizationKZero ℂ Q ≃+ Additive (UnitizationKOne ℂ J) :=
  .ofBijective (exponentialMap ι π hι hπ h)
    ⟨exponentialMap_injective hι hπ h, exponentialMap_surjective hι hπ h⟩

/-- The isomorphism `K₀(Q) ≃ K₁(J)` is the exponential map. -/
@[simp]
theorem exponentialEquiv_apply [Subsingleton (UnitizationKZero ℂ A)]
    [Subsingleton (UnitizationKOne ℂ A)] (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) (x : UnitizationKZero ℂ Q) :
    exponentialEquiv ι π hι hπ h x = exponentialMap ι π hι hπ h x :=
  (rfl)

/-- If `K₀(J)` and `K₁(J)` are trivial for an extension `0 → J → A → Q → 0`, then `K₀(A) → K₀(Q)` is
bijective. -/
theorem map_bijective_of_subsingleton_ideal [Subsingleton (UnitizationKZero ℂ J)]
    [Subsingleton (UnitizationKOne ℂ J)] (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) : Function.Bijective (map π) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨z, rfl⟩ : x ∈ (map ι).range := by rwa [range_map_eq_ker_map hι hπ h]
    rw [Subsingleton.elim z 0, _root_.map_zero]
  · rw [← AddMonoidHom.mem_range, range_map_eq_ker_exponentialMap hι hπ h, AddMonoidHom.mem_ker]
    exact Subsingleton.elim (α := UnitizationKOne ℂ J) _ _

/-- If `K₀(Q)` and `K₁(Q)` are trivial for an extension `0 → J → A → Q → 0`, then `K₀(J) → K₀(A)` is
bijective. -/
theorem map_bijective_of_subsingleton_quotient [Subsingleton (UnitizationKZero ℂ Q)]
    [Subsingleton (UnitizationKOne ℂ Q)] (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) : Function.Bijective (map ι) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨z, rfl⟩ : x ∈ (UnitizationKOne.indexMap ι π hι hπ h).range := by
      rwa [UnitizationKOne.range_indexMap_eq_ker_map]
    rw [Subsingleton.elim (α := UnitizationKOne ℂ Q) z 1]
    exact _root_.map_zero _
  · rw [← AddMonoidHom.mem_range, range_map_eq_ker_map hι hπ h]
    exact Subsingleton.elim _ _

end UnitizationKZero

/-- If `K₀(Q)` and `K₁(Q)` are trivial for an extension `0 → J → A → Q → 0`, then `K₁(J) → K₁(A)` is
bijective. -/
theorem UnitizationKOne.map_bijective_of_subsingleton_quotient [Subsingleton (UnitizationKZero ℂ Q)]
    [Subsingleton (UnitizationKOne ℂ Q)] (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) : Function.Bijective (map ι) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨z, hz⟩ : Additive.ofMul x ∈ (UnitizationKZero.exponentialMap ι π hι hπ h).range := by
      rw [UnitizationKZero.range_exponentialMap_eq_ker_map]
      exact hx
    rw [← toMul_ofMul x, ← hz, Subsingleton.elim z 0, _root_.map_zero, toMul_zero]
  · rw [← MonoidHom.mem_range, range_map_eq_ker_map hι hπ h]
    exact Subsingleton.elim _ _

/-- For an extension `0 → J → A → Q → 0`, the homomorphism `(j, f) ↦ π ∘ f` from the mapping cone of
`ι : J → A` to `SQ` induces a bijection on `K₀`. -/
theorem CStarMappingCone.unitizationKZero_map_toSuspension_bijective (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (h : Function.Exact ι π) :
    Function.Bijective (UnitizationKZero.map
      (toSuspension ι π (NonUnitalStarAlgHom.ext h.apply_apply_eq_zero))) :=
  UnitizationKZero.map_bijective_of_subsingleton_ideal (map_injective _ Function.injective_id hι)
    (toSuspension_surjective _ hπ) (exact_map_toSuspension h)

end TauCeti
