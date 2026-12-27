/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Representation.Irreducible.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.CStarAlgebra.Lift
import TauCeti.Analysis.CStarAlgebra.Representation.Irreducible.Density
import TauCeti.Analysis.InnerProductSpace.FunctionalCalculusComparison

/-!
# Kadison's transitivity theorem

Let `π` be an irreducible representation of a possibly nonunital C⋆-algebra `A` on a Hilbert space
`H`. **Kadison's transitivity theorem** says that on a finite-dimensional subspace `E ⊆ H`, every
bounded operator `T` on `H` is reproduced by an element of `A` of no larger norm: there is `a : A`
with `‖a‖ ≤ ‖T‖` and `π a ξ = T ξ` for every `ξ ∈ E`
(`NonUnitalStarAlgHom.IsIrreducible.exists_norm_le_forall_apply_eq`). When `T` is self-adjoint,
`a` can be chosen self-adjoint
(`NonUnitalStarAlgHom.IsIrreducible.exists_isSelfAdjoint_norm_le_forall_apply_eq`). Both follow
from a two-sided form, which reproduces `T` on `E` and its adjoint on a second finite-dimensional
subspace `F` with a single element of norm at most `‖T‖`
(`NonUnitalStarAlgHom.IsIrreducible.exists_norm_le_forall_apply_eq_and_forall_apply_star_eq`).
In particular `π(A) ξ = H` for every nonzero vector `ξ`, so an irreducible representation is
algebraically irreducible (`NonUnitalStarAlgHom.IsIrreducible.exists_apply_eq`).

## Implementation notes

The proof starts from the norm-controlled density theorem
`NonUnitalStarAlgHom.IsIrreducible.exists_norm_le_forall_norm_sub_apply_lt`. Iterating it on the
successive errors, which are made into operators of small norm by compressing them to the
finite-dimensional subspaces, gives a convergent series whose sum has norm at most `‖T‖ + δ` and
reproduces `T` exactly. For the exact bound, `E` and `F` are first enlarged so that the
compression `T₁` of `T` maps `E` into `F` and `T₁⋆` maps `F` into `E`. An interpolant `c` of `T₁`
is then cut down to `c - c g(c⋆c)`, where `g` vanishes on `[0, ‖T₁‖ ^ 2]`
(`TauCeti.exists_continuous_norm_sub_mul_cfcₙ_star_mul_self_le`). On `E`, the operator
`π (c⋆c)` acts as `T₁⋆ T₁`, which leaves `E` invariant with eigenvalues at most `‖T₁‖ ^ 2`, so
`g (π (c⋆c))` vanishes on `E` (`IsSelfAdjoint.cfc_apply_congr_of_mem`) and the cut-down element
still reproduces `T` on `E` and `T⋆` on `F`.

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*,
  II.6.1.12–II.6.1.13.
-/

public section

open Filter Topology
open scoped CStarAlgebra ComplexStarModule

namespace NonUnitalStarAlgHom

variable {A H : Type*} [NonUnitalCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}

omit [CompleteSpace H] in
/-- An operator composed with the orthogonal projection onto a finite-dimensional subspace has
norm at most the sum of the norms of its values on an orthonormal basis of the subspace. -/
private theorem norm_mul_starProjection_le_sum (Y : H →L[ℂ] H) {E : Submodule ℂ H}
    [FiniteDimensional ℂ E] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) :
    ‖Y * E.starProjection‖ ≤ ∑ i, ‖Y (b i)‖ := by
  rw [b.starProjection_eq_sum_rankOne, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [ContinuousLinearMap.mul_def, InnerProductSpace.comp_rankOne,
    InnerProductSpace.norm_rankOne]
  have h1 : ‖(b i : H)‖ = 1 := b.orthonormal.1 i
  rw [h1, mul_one]

variable (E F : Submodule ℂ H) [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- **One step of the iteration.** If an operator `Z` agrees with `X` on `E` and its adjoint agrees
with that of `X` on `F`, there is `a` with `‖a‖ ≤ ‖Z‖` such that `π a` approximates `X` on `E`
and its adjoint approximates that of `X` on `F`, in operator norm. -/
private theorem IsIrreducible.exists_norm_le_norm_sub_mul_starProjection_lt (hπ : π.IsIrreducible)
    {X Z : H →L[ℂ] H} (hZ : Z * E.starProjection = X * E.starProjection)
    (hZ' : star Z * F.starProjection = star X * F.starProjection) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : A, ‖a‖ ≤ ‖Z‖ ∧
      ‖(X - π a) * E.starProjection‖ + ‖star (X - π a) * F.starProjection‖ < ε := by
  set bE := stdOrthonormalBasis ℂ E
  set bF := stdOrthonormalBasis ℂ F
  set n := Module.finrank ℂ E + Module.finrank ℂ F
  have hε' : 0 < ε / (n + 1) := by positivity
  obtain ⟨a, ha, hav⟩ := hπ.exists_norm_le_forall_norm_sub_apply_lt Z
    (Sum.elim (fun i ↦ (bE i : H)) fun j ↦ (bF j : H)) hε'
  refine ⟨a, ha, ?_⟩
  have hE : ‖(X - π a) * E.starProjection‖ ≤ Module.finrank ℂ E * (ε / (n + 1)) := by
    rw [sub_mul, ← hZ, ← sub_mul]
    refine (norm_mul_starProjection_le_sum _ bE).trans ?_
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hav (Sum.inl i)).1.le
  have hF : ‖star (X - π a) * F.starProjection‖ ≤ Module.finrank ℂ F * (ε / (n + 1)) := by
    rw [star_sub, sub_mul, ← hZ', ← sub_mul, ← map_star]
    refine (norm_mul_starProjection_le_sum _ bF).trans ?_
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ (hav (Sum.inr j)).2.le
  calc _ ≤ Module.finrank ℂ E * (ε / (n + 1)) + Module.finrank ℂ F * (ε / (n + 1)) :=
        add_le_add hE hF
    _ = n / (n + 1) * ε := by simp only [n, Nat.cast_add]; ring
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        linarith

/-- **One correction step.** For every operator `X` there is `a` whose norm is at most the size of
`X` on `E` plus that of its adjoint on `F`, such that `π a` approximates `X` on `E` and its adjoint
approximates that of `X` on `F`. -/
private theorem IsIrreducible.exists_norm_le_add_norm_sub_mul_starProjection_lt
    (hπ : π.IsIrreducible) (X : H →L[ℂ] H) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : A, ‖a‖ ≤ ‖X * E.starProjection‖ + ‖star X * F.starProjection‖ ∧
      ‖(X - π a) * E.starProjection‖ + ‖star (X - π a) * F.starProjection‖ < ε := by
  -- The operator `Z = X P + Q X (1 - P)` agrees with `X` on `E` and its adjoint agrees with
  -- that of `X` on `F`; its norm is controlled by the sizes of `X` on `E` and `X⋆` on `F`.
  set P := E.starProjection
  set Q := F.starProjection
  have hP : IsIdempotentElem P := E.isIdempotentElem_starProjection
  have hQ : IsIdempotentElem Q := F.isIdempotentElem_starProjection
  have hPs : star P = P := isStarProjection_starProjection.isSelfAdjoint
  have hQs : star Q = Q := isStarProjection_starProjection.isSelfAdjoint
  set Z := X * P + Q * X * (1 - P)
  have hZ : Z * P = X * P := by
    rw [add_mul, mul_assoc (Q * X), sub_mul, one_mul, hP.eq, sub_self, mul_zero, add_zero,
      mul_assoc, hP.eq]
  have hZ' : star Z * Q = star X * Q := by
    simp only [Z, star_add, star_mul, star_sub, star_one, hPs, hQs]
    rw [add_mul, mul_assoc (1 - P), mul_assoc (star X) Q Q, hQ.eq]
    noncomm_ring
  obtain ⟨a, ha, hlt⟩ := hπ.exists_norm_le_norm_sub_mul_starProjection_lt E F hZ hZ' hε
  refine ⟨a, ha.trans ?_, hlt⟩
  have h1P : ‖1 - P‖ ≤ 1 := by
    rw [← Submodule.starProjection_orthogonal']
    exact Submodule.starProjection_norm_le _
  calc ‖Z‖ ≤ ‖X * P‖ + ‖Q * X‖ * ‖1 - P‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ ‖X * P‖ + ‖star X * Q‖ := by
        grw [h1P, mul_one, ← norm_star (Q * X), star_mul, hQs]

/-- **Kadison transitivity up to `δ`.** For an irreducible representation `π` and an operator `T`,
there is `a` with `‖a‖ ≤ ‖T‖ + δ` such that `π a` agrees with `T` on `E` and `π a⋆` agrees with
`T⋆` on `F`. -/
private theorem IsIrreducible.exists_norm_le_add_forall_apply_eq (hπ : π.IsIrreducible)
    (T : H →L[ℂ] H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : A, ‖a‖ ≤ ‖T‖ + δ ∧ (∀ ξ ∈ E, π a ξ = T ξ) ∧ ∀ η ∈ F, π (star a) η = star T η := by
  set D : (H →L[ℂ] H) → ℝ := fun X ↦ ‖X * E.starProjection‖ + ‖star X * F.starProjection‖
  have hD₀ (X) : 0 ≤ D X := by positivity
  -- The first approximation has norm at most `‖T‖`; each later correction `g X n` has norm at
  -- most the error `D X` it corrects and leaves an error below `δ / 2 ^ (n + 2)`.
  obtain ⟨a₀, ha₀, hDa₀⟩ := hπ.exists_norm_le_norm_sub_mul_starProjection_lt E F (X := T)
    rfl rfl (half_pos hδ)
  choose g hg using fun (X : H →L[ℂ] H) (n : ℕ) ↦
    hπ.exists_norm_le_add_norm_sub_mul_starProjection_lt E F X
      (show 0 < δ / 2 ^ (n + 2) by positivity)
  let s : ℕ → A := fun n ↦ Nat.rec a₀ (fun n sn ↦ sn + g (T - π sn) n) n
  have hs (n : ℕ) : s (n + 1) = s n + g (T - π (s n)) n := rfl
  have hDs (n : ℕ) : D (T - π (s n)) < δ / 2 ^ (n + 1) := by
    induction n with
    | zero => simpa [D, s] using hDa₀
    | succ n _ =>
      rw [hs, map_add, ← sub_sub]
      exact (hg _ n).2
  have hdist (n : ℕ) : dist (s n) (s (n + 1)) ≤ δ / 2 / 2 ^ n := by
    rw [hs, dist_eq_norm, sub_add_cancel_left, norm_neg]
    refine (hg _ n).1.trans ((hDs n).le.trans_eq ?_)
    rw [pow_succ]
    ring
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hdist)
  -- The errors tend to zero, and to the error of the limit.
  have hlim : Tendsto (fun n ↦ D (T - π (s n))) atTop (𝓝 (D (T - π a))) :=
    ((by fun_prop : Continuous D).comp
      (continuous_const.sub (map_continuous π))).tendsto a
      |>.comp ha
  have hzero : Tendsto (fun n ↦ D (T - π (s n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ hD₀ _) (fun n ↦ (hDs n).le) ?_
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
      (tendsto_add_atTop_nat 1))
  have hDa : D (T - π a) = 0 := tendsto_nhds_unique hlim hzero
  obtain ⟨hE, hF⟩ := (add_eq_zero_iff_of_nonneg_left (norm_nonneg _) (norm_nonneg _)).1 hDa
  refine ⟨a, ?_, ?_, ?_⟩
  · have h := dist_le_of_le_geometric_two_of_tendsto₀ hdist ha
    have h0 : s 0 = a₀ := rfl
    rw [h0, dist_comm, dist_eq_norm] at h
    linarith [norm_le_norm_sub_add a a₀]
  · intro ξ hξ
    have h := congr($(norm_eq_zero.1 hE) ξ)
    simp only [mul_apply_eq_comp, Submodule.starProjection_eq_self_iff.2 hξ, _root_.sub_apply,
      _root_.zero_apply] at h
    exact (sub_eq_zero.1 h).symm
  · intro η hη
    have h := congr($(norm_eq_zero.1 hF) η)
    simp only [mul_apply_eq_comp, Submodule.starProjection_eq_self_iff.2 hη, star_sub,
      _root_.sub_apply, _root_.zero_apply] at h
    rw [map_star]
    exact (sub_eq_zero.1 h).symm

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
/-- **Cutting down an interpolant.** Let `T` be an operator mapping the finite-dimensional subspace
`E` into `F` and with `T⋆` mapping `F` into `E`. If `π c` agrees with `T` on `E` and `π c⋆` agrees
with `T⋆` on `F`, then the same holds for some `a` with `‖a‖ ≤ ‖T‖` in place of `c`. -/
private theorem exists_norm_le_forall_apply_eq_of_forall_apply_mem [FiniteDimensional ℂ E]
    {T : H →L[ℂ] H} (hTE : ∀ ξ ∈ E, T ξ ∈ F) (hTF : ∀ η ∈ F, star T η ∈ E) {c : A}
    (hcE : ∀ ξ ∈ E, π c ξ = T ξ) (hcF : ∀ η ∈ F, π (star c) η = star T η) :
    ∃ a : A, ‖a‖ ≤ ‖T‖ ∧ (∀ ξ ∈ E, π a ξ = T ξ) ∧ ∀ η ∈ F, π (star a) η = star T η := by
  rcases (norm_nonneg T).eq_or_lt with h0 | hpos
  · have hT : T = 0 := norm_eq_zero.1 h0.symm
    exact ⟨0, by simp, fun ξ _ ↦ by simp [hT], fun η _ ↦ by simp [hT]⟩
  -- The element is `a = c - c * u` with `u = g (c⋆c)` for a cutoff `g` vanishing on `[0, ‖T‖ ^ 2]`.
  obtain ⟨g, hg, hg₀, hnorm⟩ := TauCeti.exists_continuous_norm_sub_mul_cfcₙ_star_mul_self_le c hpos
  set u := cfcₙ g (star c * c)
  have hus : IsSelfAdjoint u := cfcₙ_predicate _ _
  -- The operator `π u = g (π (c⋆c))` vanishes on `E`: there `π (c⋆c)` acts as `T⋆ T`, which
  -- leaves `E` invariant with eigenvalues at most `‖T‖ ^ 2`.
  have hx : IsSelfAdjoint (π (star c * c)) := (IsSelfAdjoint.star_mul_self c).map π
  have hxE {ζ : H} (hζ : ζ ∈ E) : π (star c * c) ζ = star T (T ζ) := by
    rw [map_mul, mul_apply_eq_comp, hcE ζ hζ, hcF _ (hTE ζ hζ)]
  have hg0 : g 0 = 0 := hg₀ 0 (sq_nonneg _)
  have hu {ξ : H} (hξ : ξ ∈ E) : π u ξ = 0 := by
    rw [NonUnitalStarAlgHomClass.map_cfcₙ π g (star c * c) hg.continuousOn hg0 (map_continuous π)
      (IsSelfAdjoint.star_mul_self c) hx, cfcₙ_eq_cfc hg.continuousOn hg0,
      hx.cfc_apply_congr_of_mem (K := E) (g := 0) (fun ζ hζ ↦ hxE hζ ▸ hTF _ (hTE ζ hζ))
        (fun μ ζ hζ hζ0 hμ ↦ hg₀ μ ?_) hg.continuousOn continuousOn_const hξ, cfc_zero]
    · rfl
    have hle : |μ| * ‖ζ‖ ≤ ‖T‖ ^ 2 * ‖ζ‖ := by
      calc |μ| * ‖ζ‖ = ‖star T (T ζ)‖ := by rw [← hxE hζ, hμ, norm_smul, RCLike.norm_ofReal]
        _ ≤ ‖T‖ ^ 2 * ‖ζ‖ := by grw [(star T).le_opNorm, T.le_opNorm, norm_star, ← mul_assoc, sq]
    exact (le_abs_self μ).trans (le_of_mul_le_mul_right hle (norm_pos_iff.2 hζ0))
  refine ⟨c - c * u, hnorm, fun ξ hξ ↦ ?_, fun η hη ↦ ?_⟩
  · rw [map_sub, map_mul, _root_.sub_apply, mul_apply_eq_comp, hu hξ, map_zero, sub_zero,
      hcE ξ hξ]
  · rw [star_sub, star_mul, hus.star_eq, map_sub, map_mul, _root_.sub_apply, mul_apply_eq_comp,
      hcF η hη, hu (hTF η hη), sub_zero]

/-- **Kadison's transitivity theorem, two-sided form.** Let `π` be an irreducible representation
of a C⋆-algebra on `H`, let `E` and `F` be finite-dimensional subspaces of `H` and let `T` be a
bounded operator on `H`. There is `a` with `‖a‖ ≤ ‖T‖` such that `π a` agrees with `T` on `E`
and `π a⋆` agrees with `T⋆` on `F`. -/
theorem IsIrreducible.exists_norm_le_forall_apply_eq_and_forall_apply_star_eq
    (hπ : π.IsIrreducible) (T : H →L[ℂ] H) :
    ∃ a : A, ‖a‖ ≤ ‖T‖ ∧ (∀ ξ ∈ E, π a ξ = T ξ) ∧ ∀ η ∈ F, π (star a) η = star T η := by
  -- Enlarge `E` and `F` so that the compression `T₁ = Q T P` maps `E'` into `F'` and `T₁⋆` maps
  -- `F'` into `E'`, while agreeing with `T` on `E` and with `T⋆` on `F`.
  set E' := E ⊔ F.map (↑(star T) : H →ₗ[ℂ] H)
  set F' := F ⊔ E'.map (T : H →ₗ[ℂ] H)
  set P := E'.starProjection
  set Q := F'.starProjection
  have hPs : star P = P := isStarProjection_starProjection.isSelfAdjoint
  have hQs : star Q = Q := isStarProjection_starProjection.isSelfAdjoint
  set T₁ := Q * T * P
  have hT₁ : ‖T₁‖ ≤ ‖T‖ := by
    have hP₁ : ‖P‖ ≤ 1 := Submodule.starProjection_norm_le _
    have hQ₁ : ‖Q‖ ≤ 1 := Submodule.starProjection_norm_le _
    calc ‖T₁‖ ≤ ‖Q‖ * ‖T‖ * ‖P‖ := norm_mul₃_le
      _ ≤ 1 * ‖T‖ * 1 := by gcongr
      _ = ‖T‖ := by ring
  have hT₁E {ξ : H} (hξ : ξ ∈ E) : T₁ ξ = T ξ := by
    have hξ' : ξ ∈ E' := Submodule.mem_sup_left hξ
    have hTξ : T ξ ∈ F' := Submodule.mem_sup_right (Submodule.mem_map_of_mem hξ')
    simp only [T₁, mul_apply_eq_comp, P, Q, Submodule.starProjection_eq_self_iff.2 hξ',
      Submodule.starProjection_eq_self_iff.2 hTξ]
  have hT₁F {η : H} (hη : η ∈ F) : star T₁ η = star T η := by
    have hη' : η ∈ F' := Submodule.mem_sup_left hη
    have hTη : star T η ∈ E' := Submodule.mem_sup_right (Submodule.mem_map_of_mem hη)
    simp only [T₁, star_mul, hPs, hQs, mul_apply_eq_comp, P, Q,
      Submodule.starProjection_eq_self_iff.2 hη', Submodule.starProjection_eq_self_iff.2 hTη]
  have hT₁mem (ξ : H) : T₁ ξ ∈ F' := by
    simpa only [T₁, mul_apply_eq_comp] using Submodule.starProjection_apply_mem F' _
  have hT₁mem' (η : H) : star T₁ η ∈ E' := by
    simpa only [T₁, star_mul, hPs, hQs, mul_assoc, mul_apply_eq_comp] using
      Submodule.starProjection_apply_mem E' _
  -- Interpolate `T₁` on `E'` and `T₁⋆` on `F'`, then cut the interpolant down to norm `‖T₁‖`.
  obtain ⟨c, -, hcE, hcF⟩ := hπ.exists_norm_le_add_forall_apply_eq E' F' T₁ one_pos
  obtain ⟨a, ha, haE, haF⟩ := exists_norm_le_forall_apply_eq_of_forall_apply_mem E' F'
    (fun ξ _ ↦ hT₁mem ξ) (fun η _ ↦ hT₁mem' η) hcE hcF
  exact ⟨a, ha.trans hT₁, fun ξ hξ ↦ (haE ξ (Submodule.mem_sup_left hξ)).trans (hT₁E hξ),
    fun η hη ↦ (haF η (Submodule.mem_sup_left hη)).trans (hT₁F hη)⟩

variable {E}

/-- **Kadison's transitivity theorem.** Let `π` be an irreducible representation of a C⋆-algebra
on `H`, let `E` be a finite-dimensional subspace of `H` and let `T` be a bounded operator on `H`.
There is `a` with `‖a‖ ≤ ‖T‖` such that `π a` agrees with `T` on `E`. -/
theorem IsIrreducible.exists_norm_le_forall_apply_eq (hπ : π.IsIrreducible) (T : H →L[ℂ] H) :
    ∃ a : A, ‖a‖ ≤ ‖T‖ ∧ ∀ ξ ∈ E, π a ξ = T ξ :=
  let ⟨a, ha, hE, _⟩ := hπ.exists_norm_le_forall_apply_eq_and_forall_apply_star_eq E ⊥ T
  ⟨a, ha, hE⟩

/-- **Kadison's transitivity theorem, self-adjoint form.** Let `π` be an irreducible
representation of a C⋆-algebra on `H`, let `E` be a finite-dimensional subspace of `H` and let
`T` be a self-adjoint operator on `H`. There is a self-adjoint `a` with `‖a‖ ≤ ‖T‖` such that
`π a` agrees with `T` on `E`. -/
theorem IsIrreducible.exists_isSelfAdjoint_norm_le_forall_apply_eq (hπ : π.IsIrreducible)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    ∃ a : A, IsSelfAdjoint a ∧ ‖a‖ ≤ ‖T‖ ∧ ∀ ξ ∈ E, π a ξ = T ξ := by
  -- The real part of a two-sided interpolant on `E` and `E` interpolates `T` on `E`.
  obtain ⟨a, ha, hE, hE'⟩ := hπ.exists_norm_le_forall_apply_eq_and_forall_apply_star_eq E E T
  refine ⟨ℜ a, (ℜ a).property, (realPart.norm_le a).trans ha, fun ξ hξ ↦ ?_⟩
  rw [map_realPart, realPart_apply_coe, _root_.smul_apply, _root_.add_apply, ← map_star,
    hE ξ hξ, hE' ξ hξ, hT.star_eq, ← two_smul ℝ (T ξ), smul_smul]
  norm_num

/-- **Irreducible representations are algebraically irreducible.** For an irreducible
representation `π` of a C⋆-algebra on `H` and a nonzero vector `ξ`, every vector of `H` is of the
form `π a ξ`. -/
theorem IsIrreducible.exists_apply_eq (hπ : π.IsIrreducible) {ξ : H} (hξ : ξ ≠ 0) (η : H) :
    ∃ a : A, π a ξ = η := by
  obtain ⟨a, -, ha⟩ := hπ.exists_norm_le_forall_apply_eq (E := ℂ ∙ ξ)
    ((inner ℂ ξ ξ)⁻¹ • InnerProductSpace.rankOne ℂ η ξ)
  refine ⟨a, (ha ξ (Submodule.mem_span_singleton_self ξ)).trans ?_⟩
  rw [_root_.smul_apply, InnerProductSpace.rankOne_apply, smul_smul,
    inv_mul_cancel₀ (inner_self_ne_zero.2 hξ), one_smul]

end NonUnitalStarAlgHom
