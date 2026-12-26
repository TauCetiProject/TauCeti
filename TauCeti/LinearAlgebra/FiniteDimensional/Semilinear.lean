/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Span.Basic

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

If `σ` is not surjective, for instance the Frobenius of an imperfect field, then an injective
endomorphism need not have a spanning range. Conversely, a semilinear endomorphism whose range spans
the space is injective for every `σ` (`LinearMap.injective_of_span_range_eq_topₛₗ`).

If every scalar difference polynomial with at least one nonzero coefficient acts surjectively,
a linear dependence among iterates transfers this solvability to the equation `Φ x - x = v`
for semilinear endomorphisms.
-/

public section

namespace LinearMap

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

omit [RingHomSurjective σ] in
/-- If the range of a semilinear endomorphism of a finite-dimensional vector space spans the space,
then the endomorphism is injective. The ring endomorphism `σ` of the scalars need not be surjective.
The converse holds if `σ` is surjective (`LinearMap.surjective_of_injectiveₛₗ`), and can fail in
dimension at least `2` otherwise. -/
theorem injective_of_span_range_eq_topₛₗ {f : V →ₛₗ[σ] V}
    (hf : Submodule.span K (Set.range f) = ⊤) : Function.Injective f := by
  let b := Module.finBasis K V
  have hsum (x : V) : f x = ∑ i, σ (b.repr x i) • f (b i) := by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smulₛₗ f _ _
  have hspan : ⊤ ≤ Submodule.span K (Set.range (f ∘ b)) :=
    (hf.symm.trans (Submodule.span_range_eq_span_range_comp_of_span_eq_top b.span_eq f)).le
  have hli : LinearIndependent K (f ∘ b) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan (Fintype.card_fin _)
  refine (injective_iff_map_eq_zero f).2 fun x hx ↦
    b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i ↦ ?_)
  rw [hsum x] at hx
  exact σ.injective ((Fintype.linearIndependent_iff.1 hli _ hx i).trans (map_zero σ).symm)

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
