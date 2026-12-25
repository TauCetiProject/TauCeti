/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Valuation.Basic
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Semilinear endomorphisms of finite-dimensional spaces

An injective linear endomorphism of a finite-dimensional vector space is surjective
(`LinearMap.surjective_of_injective`). The same holds for an endomorphism semilinear with respect
to a surjective ring endomorphism `σ` of the scalars (`LinearMap.surjective_of_injectiveₛₗ`),
and consequently an injective linear map `f : M →ₗ[K] N` from a finite-dimensional space is
bijective whenever there is an injective `σ`-semilinear map `g : N →ₛₗ[σ] M`
(`LinearMap.bijective_of_injective_of_injectiveₛₗ`). The main example is the Frobenius of an
isocrystal, which is semilinear with respect to an automorphism of the coefficient field. It
follows that an injective semilinear map induces an injective map on the quotient by a
finite-dimensional stable subspace (`Submodule.injective_mapQ_of_injectiveₛₗ`).

If every scalar difference polynomial with at least one nonzero coefficient acts surjectively,
a linear dependence among iterates transfers this solvability to the equation `Φ x - x = v`
for semilinear endomorphisms.

In a vector space of rank one, let a `σ`-semilinear endomorphism multiply a nonzero vector by `a`.
If `σ` preserves a valuation, then the valuation of `a` does not depend on the vector
(`LinearMap.valuation_eq_of_apply_eq_smul_of_finrank_eq_one`).
-/

public section

namespace LinearMap

/-- Let `Φ` be a `σ`-semilinear endomorphism of a vector space of rank one, and let `σ` preserve the
valuation `v`. If `Φ` multiplies nonzero vectors `x` and `y` by `a` and `b`, then `v a = v b`. -/
theorem valuation_eq_of_apply_eq_smul_of_finrank_eq_one {K V Γ₀ : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [LinearOrderedCommGroupWithZero Γ₀] {σ : K →+* K}
    {Φ : V →ₛₗ[σ] V} (hV : Module.finrank K V = 1) {v : Valuation K Γ₀}
    (hv : ∀ x, v (σ x) = v x) {a b : K} {x y : V} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : Φ x = a • x) (hy : Φ y = b • y) : v a = v b := by
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hV hx0 y
  rw [map_smulₛₗ, hx, smul_smul, smul_smul] at hy
  have h : σ c * a = b * c := smul_left_injective K hx0 hy
  have hvc := congrArg v h
  rw [map_mul, map_mul, hv, mul_comm (v b)] at hvc
  exact mul_left_cancel₀ (v.ne_zero_iff.2 (left_ne_zero_of_smul hy0)) hvc

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {σ : K →+* K} [RingHomSurjective σ]

/-- An injective endomorphism of a finite-dimensional vector space that is semilinear with
respect to a surjective ring endomorphism of the scalars is surjective. -/
theorem surjective_of_injectiveₛₗ {f : V →ₛₗ[σ] V} (hf : Function.Injective f) :
    Function.Surjective f := by
  have hσ : Function.Bijective σ := ⟨σ.injective, RingHomSurjective.is_surjective⟩
  have hrank : Module.rank K V = Module.rank K (range f) :=
    rank_eq_of_equiv_equiv σ
      (AddEquiv.ofBijective f.rangeRestrict.toAddMonoidHom
        ⟨fun x y h => hf (congrArg Subtype.val h), f.surjective_rangeRestrict⟩)
      hσ fun r x => Subtype.ext (map_smulₛₗ f r x)
  rw [← range_eq_top]
  exact Submodule.eq_top_of_finrank_eq (congrArg Cardinal.toNat hrank).symm

omit [FiniteDimensional K V] in
/-- If an injective endomorphism, semilinear with respect to a surjective ring endomorphism of the
scalars, maps a finite-dimensional subspace `U` into itself, then it induces an injective map on the
quotient by `U`. -/
theorem _root_.Submodule.injective_mapQ_of_injectiveₛₗ (U : Submodule K V)
    [FiniteDimensional K U] {f : V →ₛₗ[σ] V} (hU : U ≤ U.comap f) (hf : Function.Injective f) :
    Function.Injective (U.mapQ U f hU) := by
  refine (U.mapQ_injective_iff U f hU).2 fun x hx => ?_
  -- the restriction of `f` to `U` is injective, hence onto `U`
  obtain ⟨u, hu⟩ := surjective_of_injectiveₛₗ (f := f.restrict hU)
    (fun x y h => Subtype.ext (hf (congrArg Subtype.val h))) ⟨f x, hx⟩
  rw [← hf (congrArg Subtype.val hu)]
  exact u.property

/-- Over a division ring `K`, an injective linear map `f : M →ₗ[K] N` from a finite-dimensional
module `M` is bijective if there is an injective `σ`-semilinear map `g : N →ₛₗ[σ] M`
for a surjective ring endomorphism `σ : K →+* K`. -/
theorem bijective_of_injective_of_injectiveₛₗ {K M N : Type*} [DivisionRing K]
    [AddCommGroup M] [Module K M] [Module.Finite K M] [AddCommGroup N] [Module K N]
    {σ : K →+* K} [RingHomSurjective σ] (f : M →ₗ[K] N) (hf : Function.Injective f)
    (g : N →ₛₗ[σ] M) (hg : Function.Injective g) :
    Function.Bijective f := by
  have hsurj : Function.Surjective (g ∘ f) :=
    LinearMap.surjective_of_injectiveₛₗ (f := g.comp f) (hg.comp hf)
  exact ⟨hf, hsurj.of_comp_left hg⟩

open Finset Function

/-- If every scalar difference polynomial in `σ` with at least one nonzero coefficient acts
surjectively, then `Φ - 1` is surjective for each finite-dimensional `σ`-semilinear endomorphism.
The hypothesis contains the surjectivity of `σ`, as the polynomial with the single term `σ`. -/
theorem surjective_sub_id_of_surjective_sum_mul_iterate {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {σ : K →+* K}
    (hσ : ∀ (s : Finset ℕ) (a : ℕ → K), (∃ i ∈ s, a i ≠ 0) →
      Surjective (fun x : K => ∑ i ∈ s, a i * σ^[i] x))
    (Φ : V →ₛₗ[σ] V) : Surjective (fun x => Φ x - x) := by
  classical
  intro v
  -- The first `finrank + 1` iterates of the target vector satisfy a nonzero relation.
  let n := Module.finrank K V
  let u (i : Fin (n + 1)) := Φ^[n - i.val] v
  have hu : ¬ LinearIndependent K u := by
    intro h
    simpa [n] using h.fintype_card_le_finrank
  obtain ⟨a, ha, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hu
  -- Untwist each relation coefficient by the corresponding Frobenius power.
  have hsurj : Surjective σ := by simpa using hσ {1} 1 ⟨1, by simp⟩
  choose c hinv using fun i : Fin (n + 1) => hsurj.iterate (n - i.val) (a i)
  let d := Function.extend Fin.val c 0
  have hd : ∃ i ∈ Finset.range (n + 1), d i ≠ 0 := by
    refine ⟨i₀, Finset.mem_range.mpr i₀.isLt, ?_⟩
    simp only [d, Fin.val_injective.extend_apply]
    intro hi
    apply hi₀
    rw [← hinv i₀, hi]
    exact iterate_fixed (map_zero σ) _
  obtain ⟨z, hz⟩ := hσ _ d hd (-1)
  let w (i : Fin (n + 1)) := (c i * σ^[i.val] z) • v
  have hsum : ∑ i, w i = -v := by
    have hz' : (∑ i : Fin (n + 1), c i * σ^[i.val] z) = -1 := by
      simpa only [← Fin.sum_univ_eq_sum_range, d, Fin.val_injective.extend_apply] using hz
    simp only [w, ← sum_smul, hz', neg_one_smul]
  have hiter (i : Fin (n + 1)) :
      Φ^[n - i.val] (w i) = σ^[n] z • (a i • u i) := by
    have hindex : n - i.val + i.val = n := Nat.sub_add_cancel (by omega)
    have hscalar : σ^[n - i.val] (c i * σ^[i.val] z) = σ^[n] z * a i := by
      rw [iterate_map_mul, hinv, ← iterate_add_apply, hindex, mul_comm]
    simp only [w, u, TauCeti.iterate_map_smulₛₗ Φ, hscalar, smul_smul]
  -- The iterated terms sum to zero, and their starting terms sum to `-v`.
  refine ⟨∑ i : Fin (n + 1), ∑ j ∈ Finset.range (n - i.val), Φ^[j] (w i), ?_⟩
  dsimp only
  rw [map_sum, ← sum_sub_distrib]
  simp_rw [TauCeti.map_sum_iterate_sub, hiter]
  rw [sum_sub_distrib, ← smul_sum]
  simp [ha, hsum]

end LinearMap
