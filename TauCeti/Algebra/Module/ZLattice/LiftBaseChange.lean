/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.DFinsupp.FiniteInfinite
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.GroupTheory.FiniteAbelian.IntegralDual

/-!
# Finitely generated abelian groups with injective real extension

Let `H` be a finitely generated abelian group and `l : H → E` an additive map into a real normed
space whose real extension `ℝ ⊗[ℤ] H → E`, `r ⊗ x ↦ r • l x`, is injective. Then `l` has finite
preimages of bounded sets (`LinearMap.finite_preimage_of_injective_liftBaseChange`). Under this
hypothesis the kernel of `l` is exactly the torsion subgroup of `H`, which is finite, and the
images of a basis of the free part are linearly independent over `ℝ`, so they span a discrete
subgroup of their real span. In terms of a norm `x ↦ ‖L x‖` on `ℝ ⊗[ℤ] H`, given by an injective
linear map `L` into a normed space, only finitely many `x : H` have `‖L (1 ⊗ x)‖ ≤ r`
(`LinearMap.finite_setOf_norm_one_tmul_le`).

The hypothesis cannot be weakened to injectivity of `l` itself: the map `ℤ² → ℝ`,
`(a, b) ↦ a + b √2`, is injective, but its image is dense, so the preimage of `[-1, 1]` is
infinite.

The typical instance is the period map of a compact manifold `X`: `H = H₂(X; ℤ)`, and `l` records
the integrals of finitely many closed forms whose de Rham classes span `H²(X; ℝ)`. By the de Rham
and universal coefficient theorems its real extension is injective. A bound on these integrals
then leaves only finitely many integral classes, including their torsion parts. This is the
finiteness step of Gromov compactness: integrals of a fixed form over a curve are bounded by the
comass of the form times the area of the curve.

A family `θ i : H →+ ℝ` that spans the real vector space `H →+ ℝ` gives such an `l`: evaluation
at the `θ i` has injective real extension `ℝ ⊗[ℤ] H → (ι → ℝ)`, already for finitely many of
the `θ i`, and only finitely many `A : H` satisfy `∀ i, |θ i A| ≤ C i`. Torsion elements are not
lost: each such window contains whole cosets of the finite torsion subgroup. The spanning
hypothesis cannot be weakened to joint injectivity modulo torsion, by the same `ℤ²` example. For
the period maps of closed forms on a manifold the spanning hypothesis is de Rham's theorem on
periods (`TauCeti.span_range_closedFormHomologyPeriod`), which is how Gromov's finiteness of the
classes of pseudoholomorphic curves of bounded area is derived
(`TauCeti.SmoothTwoForm.Tames.finite_setOf_isCurveClass_closedFormHomologyPeriod_le`).

## Main results

* `LinearIndependent.finite_setOf_sum_intCast_smul_mem`: only finitely many integer
  combinations of linearly independent vectors lie in a bounded set.
* `LinearIndependent.finite_inter_span_int`: the `ℤ`-span of a finite linearly independent family
  in a real normed space meets every bounded set in a finite set.
* `LinearMap.finite_preimage_of_injective_liftBaseChange`: the preimage of a bounded set is
  finite.
* `LinearMap.finite_setOf_norm_one_tmul_le`: only finitely many elements of `H` have bounded norm
  in `ℝ ⊗[ℤ] H`.
* `TauCeti.liftBaseChange_pi_injective_of_span_eq_top`: evaluation at a family spanning
  `H →+ ℝ` has injective real extension.
* `TauCeti.exists_finset_liftBaseChange_pi_injective`: finitely many members of such a family
  already have injective real extension.
* `TauCeti.finite_setOf_forall_abs_apply_le`: only finitely many elements have all pairings
  with such a family in a bounded window.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985),
  307–347.
-/

public section

open Module Submodule
open scoped TensorProduct

namespace LinearIndependent

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Only finitely many integer combinations of finitely many linearly independent vectors of a
real normed space lie in a given bounded set. -/
theorem finite_setOf_sum_intCast_smul_mem {v : ι → E} (hv : LinearIndependent ℝ v) {s : Set E}
    (hs : Bornology.IsBounded s) : {a : ι → ℤ | ∑ i, (a i : ℝ) • v i ∈ s}.Finite := by
  classical
  -- Integer combinations of `v` lie in the lattice spanned by `v` in its real span.
  let b := Basis.span hv
  have : FiniteDimensional ℝ (span ℝ (Set.range v)) := Module.Finite.of_basis b
  let φ : (ι → ℤ) → span ℝ (Set.range v) := fun a => b.equivFun.symm fun i => (a i : ℝ)
  have hφ : Function.Injective φ :=
    b.equivFun.symm.injective.comp fun a a' h => funext fun i => by
      exact_mod_cast congrFun h i
  have hφv : ∀ a, (φ a : E) = ∑ i, (a i : ℝ) • v i := by
    intro a
    simp [φ, b, Basis.equivFun_symm_apply, Basis.span_apply]
  have hs' : Bornology.IsBounded (((↑) : span ℝ (Set.range v) → E) ⁻¹' s) :=
    isometry_subtypeVal.antilipschitzWith.isBounded_preimage hs
  refine ((ZSpan.setFinite_inter b hs').preimage hφ.injOn).subset fun a ha =>
    Set.mem_preimage.2 ⟨?_, ?_⟩
  · simpa [hφv] using ha
  · simp only [φ, Basis.equivFun_symm_apply, SetLike.mem_coe]
    exact sum_mem fun i _ => by
      rw [Int.cast_smul_eq_zsmul]
      exact zsmul_mem (subset_span (Set.mem_range_self i)) _

omit [Fintype ι] in
/-- **Discreteness of the integer span of an independent family**: the `ℤ`-span of a finite linearly
independent family in a real normed space, of any dimension, meets every bounded set in a finite
set. -/
theorem finite_inter_span_int [Finite ι] {b : ι → E} (hb : LinearIndependent ℝ b) {s : Set E}
    (hs : Bornology.IsBounded s) : (s ∩ Submodule.span ℤ (Set.range b)).Finite := by
  let : Fintype ι := Fintype.ofFinite ι
  refine ((hb.finite_setOf_sum_intCast_smul_mem hs).image
    (fun a : ι → ℤ ↦ ∑ i, (a i : ℝ) • b i)).subset ?_
  rintro x ⟨hxs, hx⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  refine ⟨a, ?_, ?_⟩
  · simpa only [Set.mem_ofPred_eq, Int.cast_smul_eq_zsmul] using hxs
  · simp only [Int.cast_smul_eq_zsmul]

end LinearIndependent

namespace LinearMap

variable {H E : Type*} [AddCommGroup H] [AddGroup.FG H] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finitely generated abelian group `H` mapped additively into a real normed space, with
injective real extension `ℝ ⊗[ℤ] H → E`, has finite preimages of bounded sets. -/
theorem finite_preimage_of_injective_liftBaseChange (l : H →ₗ[ℤ] E)
    (hl : Function.Injective (l.liftBaseChange ℝ)) {s : Set E} (hs : Bornology.IsBounded s) :
    (l ⁻¹' s).Finite := by
  classical
  obtain ⟨n, ι, _, p, hp, k, ⟨e⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod H
  have : ∀ i, NeZero (p i ^ k i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : Finite (DirectSum ι fun i => ZMod (p i ^ k i)) :=
    inferInstanceAs (Finite (Π₀ i, ZMod (p i ^ k i)))
  -- The free part `j : ℤⁿ → H` and the images `v` of its standard basis.
  let j : (Fin n →₀ ℤ) →ₗ[ℤ] H :=
    (e.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _)).toIntLinearMap
  let v : Fin n → E := l ∘ j ∘ Finsupp.basisSingleOne
  -- The real extension of `l ∘ j` factors through that of `l`, along the base change of the
  -- injection `j`, which is injective since `ℝ` is flat over `ℤ`. So `v` is linearly independent.
  have hv : LinearIndependent ℝ v := by
    have hj : Function.Injective j := e.symm.injective.comp fun x y h => (Prod.mk.inj h).1
    have hfac : (l ∘ₗ j).liftBaseChange ℝ = l.liftBaseChange ℝ ∘ₗ j.baseChange ℝ := by
      ext; simp
    refine (liftBaseChange_injective_iff (l ∘ₗ j) Finsupp.basisSingleOne).1 ?_
    rw [hfac, LinearMap.coe_comp, LinearMap.baseChange_eq_lTensor]
    exact hl.comp (Module.Flat.lTensor_preserves_injective_linearMap j hj)
  -- The torsion part maps to zero, since `E` is torsion-free, so `l x` is the combination of `v`
  -- with the free coordinates of `x`.
  have : HasUniqueDiv E := .of_isTorsionFree ℝ E
  have hlx : ∀ x, l x = ∑ i, ((e x).1 i : ℝ) • v i := fun x ↦ by
    have h := l.toAddMonoidHom.apply_eq_sum_zsmul_of_addEquiv e x
    simp only [LinearMap.toAddMonoidHom_coe] at h
    simp [h, v, j, Int.cast_smul_eq_zsmul]
  -- An element of the preimage is determined by its free coordinates, of which there are finitely
  -- many choices, and its finitely many possible torsion parts.
  refine (((hv.finite_setOf_sum_intCast_smul_mem hs).prod Set.finite_univ).image
    fun y => e.symm (Finsupp.equivFunOnFinite.symm y.1, y.2)).subset fun x hx => ?_
  refine ⟨(⇑(e x).1, (e x).2), ⟨?_, Set.mem_univ _⟩, ?_⟩
  · simpa [hlx] using hx
  · simp

/-- **A finitely generated abelian group has finitely many elements of bounded norm.** For an
injective linear map `L` from `ℝ ⊗[ℤ] H` into a normed space, so that `x ↦ ‖L x‖` is a norm on
`ℝ ⊗[ℤ] H`, only finitely many `x : H` have `‖L (1 ⊗ x)‖ ≤ r`. -/
theorem finite_setOf_norm_one_tmul_le (L : ℝ ⊗[ℤ] H →ₗ[ℝ] E)
    (hL : Function.Injective L) (r : ℝ) : {x : H | ‖L (1 ⊗ₜ x)‖ ≤ r}.Finite := by
  -- `l x = L (1 ⊗ x)` has real extension `L`.
  let l := (LinearMap.liftBaseChangeEquiv ℝ).symm L
  refine (l.finite_preimage_of_injective_liftBaseChange (by simpa [l] using hL)
    (Metric.isBounded_closedBall (x := 0) (r := r))).subset fun x hx ↦ ?_
  simpa [l] using hx

end LinearMap

namespace TauCeti

open Set

variable {H ι : Type*} [AddCommGroup H]

/-- If the real-valued homomorphisms `θ i` span `H →+ ℝ`, then evaluation at them has injective
real extension `ℝ ⊗[ℤ] H → (ι → ℝ)`. For finite `ι` this is the injectivity hypothesis of
`TauCeti.IsComassBounded.finite_setOf_area_le`. -/
theorem liftBaseChange_pi_injective_of_span_eq_top (θ : ι → H →+ ℝ)
    (hθ : Submodule.span ℝ (range θ) = ⊤) :
    Function.Injective
      ((LinearMap.pi fun i ↦ (θ i).toIntLinearMap : H →ₗ[ℤ] ι → ℝ).liftBaseChange ℝ) := by
  -- Real-valued homomorphisms on `H` are the real linear functionals on `ℝ ⊗[ℤ] H`.
  let Ψ : (H →+ ℝ) ≃ₗ[ℝ] Module.Dual ℝ (TensorProduct ℤ ℝ H) :=
    (addMonoidHomLequivInt ℝ).trans (LinearMap.liftBaseChangeEquiv ℝ)
  set l : H →ₗ[ℤ] ι → ℝ := LinearMap.pi fun i ↦ (θ i).toIntLinearMap
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦
    (Module.forall_dual_apply_eq_zero_iff ℝ x).1 fun φ ↦ ?_
  have hΨ (i : ι) (y : TensorProduct ℤ ℝ H) : Ψ (θ i) y = l.liftBaseChange ℝ y i := by
    induction y using TensorProduct.inductionOn <;> simp_all [Ψ, l]
  have hx' (g : H →+ ℝ) (hg : g ∈ Submodule.span ℝ (range θ)) : Ψ g x = 0 := by
    induction hg using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨i, rfl⟩ := hf
      simpa [hx] using hΨ i x
    | zero => simp
    | add => simp_all
    | smul => simp_all
  simpa using hx' (Ψ.symm φ) (by simp [hθ])

/-- **Finitely many homomorphisms suffice.** In a finitely generated abelian group `H`, if the
real-valued homomorphisms `θ i` span `H →+ ℝ`, then finitely many of them, indexed by a finset `s`,
already have injective real extension `ℝ ⊗[ℤ] H → (s → ℝ)`. -/
theorem exists_finset_liftBaseChange_pi_injective [AddGroup.FG H] (θ : ι → H →+ ℝ)
    (hθ : Submodule.span ℝ (range θ) = ⊤) :
    ∃ s : Finset ι, Function.Injective
      ((LinearMap.pi fun i : s ↦ (θ i).toIntLinearMap : H →ₗ[ℤ] s → ℝ).liftBaseChange ℝ) := by
  classical
  have : FiniteDimensional ℝ (H →+ ℝ) :=
    ((addMonoidHomLequivInt ℝ).trans (LinearMap.liftBaseChangeEquiv ℝ)).symm.finiteDimensional
  -- A finite linearly independent subfamily `b` of the `θ i` still spans.
  obtain ⟨b, hbθ, hbspan, hb⟩ := exists_linearIndependent ℝ (range θ)
  have : Fintype b := hb.setFinite.fintype
  choose c hc using fun f : b ↦ hbθ f.property
  refine ⟨Finset.univ.image c, liftBaseChange_pi_injective_of_span_eq_top _ ?_⟩
  refine eq_top_iff.2 (hθ ▸ hbspan ▸ Submodule.span_mono fun f hf ↦ ?_)
  exact ⟨⟨c ⟨f, hf⟩, Finset.mem_image_of_mem c (Finset.mem_univ _)⟩, hc ⟨f, hf⟩⟩

/-- **Bounded real pairings cut out a finite set.** In a finitely generated abelian group `H`, if
the real-valued homomorphisms `θ i` span `H →+ ℝ`, then only finitely many elements have all
pairings `|θ i A| ≤ C i`. -/
theorem finite_setOf_forall_abs_apply_le [AddGroup.FG H] (θ : ι → H →+ ℝ)
    (hθ : Submodule.span ℝ (range θ) = ⊤) (C : ι → ℝ) :
    {A : H | ∀ i, |θ i A| ≤ C i}.Finite := by
  obtain ⟨s, hs⟩ := exists_finset_liftBaseChange_pi_injective θ hθ
  refine (LinearMap.finite_preimage_of_injective_liftBaseChange _ hs
    (Bornology.IsBounded.pi fun i : s ↦ Metric.isBounded_Icc (-C i) (C i))).subset fun A hA ↦ ?_
  simp only [mem_preimage, mem_pi, mem_univ, forall_const, mem_Icc]
  intro i
  simpa using abs_le.1 (hA i)

end TauCeti
