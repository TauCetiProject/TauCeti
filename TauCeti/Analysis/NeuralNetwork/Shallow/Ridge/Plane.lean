/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Shallow.Ridge.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.Analysis.LocallyConvex.SeparatingDual
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Polarization
import TauCeti.Topology.ContinuousMap.CompactConvergence.Polynomial

/-!
# Ridge functions with infinitely many directions in the plane

For a set `Ω` of directions in a real inner product space `E`, `ridgeSpan Ω` is the span of the
ridge functions `x ↦ h ⟪a, x⟫` with `a ∈ Ω` and `h : ℝ → ℝ` continuous. This file proves that in
dimension two `ridgeSpan Ω` is dense on compact sets if and only if the nonzero points of `Ω` span
infinitely many lines. Each direction is proved in greater generality:

* in finite dimension, `ridgeSpan Ω` is dense on compact sets if no nonzero polynomial vanishes on
  all the lines through the origin and the points of `Ω`;
* in every real inner product space, `ridgeSpan Ω` is not dense on compact sets if `Ω` is covered by
  finitely many subspaces with nonzero orthogonal complement, in particular if the dimension is at
  least two and the points of `Ω` lie on finitely many lines through the origin.

## Main results

* `TauCeti.denseOnCompacts_ridgeSpan_of_forall_eval_eq_zero`: the criterion for density.
* `TauCeti.not_denseOnCompacts_ridgeSpan_of_subset_iUnion`: the obstruction to density.
* `TauCeti.not_denseOnCompacts_ridgeSpan_of_finite_lines`: finitely many lines do not suffice in
  dimension at least two.
* `TauCeti.denseOnCompacts_ridgeSpan_iff_infinite_lines`: the characterization in dimension two.

## References

* Allan Pinkus, *Ridge Functions*, Cambridge Tracts in Mathematics 205, Cambridge University
  Press, 2015: p. 61 for the characterization in the plane, attributed there to Logan and Shepp;
  Proposition 6.4, p. 64, for finitely many lines.
-/

public section

open scoped Pointwise RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Let `u` be an orthonormal basis of `E` indexed by a finite type. If the zero polynomial is the
only polynomial in the coordinates `⟪u i, x⟫` that vanishes at every real multiple `t • a` of every
`a ∈ Ω`, then the ridge functions with directions in `Ω` span a subspace that is dense on compact
sets. -/
theorem denseOnCompacts_ridgeSpan_of_forall_eval_eq_zero {ι : Type*} [Fintype ι]
    (u : OrthonormalBasis ι ℝ E) {Ω : Set E}
    (hΩ : ∀ q : MvPolynomial ι ℝ,
      (∀ a ∈ Ω, ∀ t : ℝ, MvPolynomial.eval (fun i => ⟪u i, t • a⟫) q = 0) → q = 0) :
    DenseOnCompacts (ridgeSpan Ω : Set (E → ℝ)) := by
  -- Evaluation in the coordinates of `u`; it maps powers of linear forms to ridge functions.
  let ev : MvPolynomial ι ℝ →ₗ[ℝ] E → ℝ :=
    LinearMap.pi fun x => (MvPolynomial.aeval fun i => ⟪u i, x⟫).toLinearMap
  have hev (c : E) (n : ℕ) :
      ev ((∑ i, ⟪u i, c⟫ • MvPolynomial.X i) ^ n) = fun x => ⟪c, x⟫ ^ n := by
    ext x
    simp [ev, ← u.sum_inner_mul_inner c x, real_inner_comm c]
  -- By polarization every power of every linear form lies in the span.
  have hpow (c : E) (n : ℕ) : (fun x => ⟪c, x⟫ ^ n) ∈ ridgeSpan Ω := by
    have hspan := MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule
      ((fun a i => ⟪u i, a⟫) '' ((Set.univ : Set ℝ) • Ω))
      (fun q hq => hΩ q fun a ha t => hq _ ⟨t • a, Set.smul_mem_smul trivial ha, rfl⟩) n
    rw [← hev]
    refine Submodule.map_le_iff_le_comap.mp ?_
      (sum_smul_X_pow_mem_homogeneousSubmodule (fun i => ⟪u i, c⟫) n)
    rw [← hspan, Submodule.map_span, Submodule.span_le, ← ridgeSpan_univ_smul]
    rintro _ ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
    simp only [hev]
    exact compInner_mem_ridgeSpan ha (continuous_pow n)
  -- Every ridge function is approximated by polynomials in the same linear form.
  have hle : ridgeSpan (Set.univ : Set E) ≤ (ridgeSpan Ω).closureOnCompacts := by
    refine ridgeSpan_le_iff.mpr fun c _ h hh => ?_
    refine Submodule.mem_closureOnCompacts.mpr <|
      comp_mem_closureOnCompacts (e := fun x : E => ⟪c, x⟫) (by fun_prop) ?_
        (denseOnCompacts_polynomial_eval.mem_closureOnCompacts hh)
    rintro _ ⟨p, rfl⟩
    have hp : (fun t => p.eval t) ∘ (fun x => ⟪c, x⟫) =
        ∑ n ∈ p.support, p.coeff n • fun x => ⟪c, x⟫ ^ n := by
      ext x
      simp [Polynomial.eval_eq_sum, Polynomial.sum_def]
    beta_reduce
    rw [SetLike.mem_coe, hp]
    exact Submodule.sum_smul_mem _ _ fun n _ => hpow c n
  exact denseOnCompacts_span_ridge.of_approx <| by
    simpa only [Submodule.coe_closureOnCompacts] using SetLike.coe_subset_coe.mpr hle

/-- If the directions `Ω` are covered by finitely many subspaces, each with a nonzero orthogonal
complement, then the ridge functions with directions in `Ω` do not span a subspace that is dense on
compact sets. The dimension of `E` may be infinite. -/
theorem not_denseOnCompacts_ridgeSpan_of_subset_iUnion {ι : Type*} [Finite ι]
    {V : ι → Submodule ℝ E} (hV : ∀ i, (V i)ᗮ ≠ ⊥) {Ω : Set E} (hΩ : Ω ⊆ ⋃ i, (V i : Set E)) :
    ¬ DenseOnCompacts (ridgeSpan Ω : Set (E → ℝ)) := by
  classical
  intro hdense
  let : Fintype ι := Fintype.ofFinite ι
  choose v hv hv0 using fun i => Submodule.exists_mem_ne_zero_of_ne_bot (hV i)
  obtain ⟨w, hw⟩ := SeparatingDual.exists_forall_apply_ne_zero (𝕜 := ℝ) v hv0
  -- The alternating sum of the values at the vertices of the parallelepiped spanned by `v`.
  let L : (E → ℝ) →ₗ[ℝ] ℝ :=
    ∑ s : Finset ι, (-1 : ℝ) ^ s.card • LinearMap.proj (∑ i ∈ s, v i)
  have hL (g : E → ℝ) : L g = ∑ s : Finset ι, (-1) ^ s.card * g (∑ i ∈ s, v i) := by simp [L]
  have hLcont : Continuous L := by
    simp only [funext hL]
    fun_prop
  -- It vanishes on ridge functions, which do not change along one of the edges.
  have hker : ridgeSpan Ω ≤ L.ker := by
    refine ridgeSpan_le_iff.mpr fun a ha h _ => ?_
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hΩ ha)
    have haj : ⟪a, v j⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hj (hv j)
    rw [LinearMap.mem_ker, hL, ← Finset.powerset_univ, ← Finset.insert_erase (Finset.mem_univ j),
      Finset.sum_powerset_insert (Finset.notMem_erase j _), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s hs => ?_
    have hjs : j ∉ s := fun hjs => Finset.notMem_erase j _ (Finset.mem_powerset.mp hs hjs)
    rw [Finset.card_insert_of_notMem hjs, Finset.sum_insert hjs, inner_add_right, haj, zero_add]
    ring
  -- On the exponential of a linear form it factors as a product.
  have hexp : L (fun x => Real.exp (w x)) = ∏ i, (1 - Real.exp (w (v i))) := by
    simp only [sub_eq_add_neg, Finset.prod_one_add, Finset.powerset_univ, hL, map_sum,
      Real.exp_sum, Finset.prod_neg]
  have hzero : L (fun x => Real.exp (w x)) = 0 :=
    closure_minimal hker (isClosed_singleton.preimage hLcont)
      (closureOnCompacts_subset_closure _ (hdense.mem_closureOnCompacts (by fun_prop)))
  rw [hexp, Finset.prod_eq_zero_iff] at hzero
  obtain ⟨i, -, hi⟩ := hzero
  exact hw i (Real.exp_eq_one_iff _ |>.mp (sub_eq_zero.mp hi).symm)

/-- In dimension at least two, possibly infinite, the ridge functions whose directions lie on
finitely many lines through the origin do not span a subspace that is dense on compact sets. -/
theorem not_denseOnCompacts_ridgeSpan_of_finite_lines (hE : 1 < Module.rank ℝ E) {Ω : Set E}
    (hΩ : ((fun a => Submodule.span ℝ {a}) '' (Ω \ {0})).Finite) :
    ¬ DenseOnCompacts (ridgeSpan Ω : Set (E → ℝ)) := by
  have := (hΩ.insert ⊥).to_subtype
  refine not_denseOnCompacts_ridgeSpan_of_subset_iUnion
    (V := fun l : ↥(insert ⊥ ((fun a => Submodule.span ℝ {a}) '' (Ω \ {0}))) => l.val)
    (fun l => ?_) fun a ha => ?_
  · obtain ⟨a, ha⟩ : ∃ a, Submodule.span ℝ {a} = l.val := by
      rcases l.property with hl | ⟨a, -, hl⟩
      exacts [⟨0, (Submodule.span_zero_singleton ℝ).trans hl.symm⟩, ⟨a, hl⟩]
    rw [← ha, Ne, Submodule.orthogonal_eq_bot_iff]
    intro htop
    have h1 := rank_span_le (R := ℝ) ({a} : Set E)
    rw [htop, rank_top, Cardinal.mk_singleton] at h1
    exact h1.not_gt hE
  · rcases eq_or_ne a 0 with rfl | ha0
    · exact Set.mem_iUnion.mpr ⟨⟨⊥, Set.mem_insert _ _⟩, Submodule.zero_mem _⟩
    · exact Set.mem_iUnion.mpr ⟨⟨_, Set.mem_insert_of_mem _ ⟨a, ⟨ha, ha0⟩, rfl⟩⟩,
        Submodule.mem_span_singleton_self a⟩

/-- **Ridge functions in the plane.** If `E` has dimension two, the ridge functions with directions
in `Ω` span a subspace that is dense on compact sets if and only if the nonzero points of `Ω` span
infinitely many distinct lines. -/
theorem denseOnCompacts_ridgeSpan_iff_infinite_lines (hE : Module.finrank ℝ E = 2) (Ω : Set E) :
    DenseOnCompacts (ridgeSpan Ω : Set (E → ℝ)) ↔
      ((fun a => Submodule.span ℝ {a}) '' (Ω \ {0})).Infinite := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  refine ⟨fun h hfin => not_denseOnCompacts_ridgeSpan_of_finite_lines
    (Module.one_lt_rank_of_one_lt_finrank (by omega)) hfin h, fun h => ?_⟩
  let u : OrthonormalBasis (Fin 2) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hE)
  have hu (x : E) : u.toBasis.equivFun x = fun i => ⟪u i, x⟫ := by
    ext i
    simp [u.repr_apply_apply]
  refine denseOnCompacts_ridgeSpan_of_forall_eval_eq_zero u fun q hq =>
    MvPolynomial.eq_zero_of_infinite_lines (S := u.toBasis.equivFun '' (Ω \ {0})) ?_ ?_
  · convert h.image (Submodule.map_injective_of_injective u.toBasis.equivFun.injective).injOn
      using 1
    simp [Set.image_image, Submodule.map_span]
  · rintro _ ⟨a, ⟨ha, -⟩, rfl⟩ t
    rw [← map_smul, hu]
    exact hq a ha t

end TauCeti
