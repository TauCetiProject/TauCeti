/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.InvariantForm
public import TauCeti.Algebra.AlgebraicGroup.Solvable.LieKolchin
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Subcomodule
import TauCeti.Algebra.Bialgebra.GroupLike.Torsion
import TauCeti.LinearAlgebra.BilinearForm.TotallyIsotropic
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Invariant maximal isotropic subspaces for connected solvable groups

A finite-dimensional representation of a reduced connected solvable affine group over an
algebraically closed field, with a nondegenerate invariant symmetric bilinear form, has an
invariant totally isotropic subspace `N` of half the dimension, rounded down:
`dim M ≤ 2 dim N + 1`. This holds in every characteristic. It is the orthogonal counterpart of
`LinearMap.BilinForm.IsAlt.exists_lagrangian_subcomodule_of_isSolvable`, and the
isotropic-subspace step in conjugating connected solvable subgroups of orthogonal groups into the
stabilizer of a complete isotropic flag.

Choose a maximal invariant isotropic subspace `N`. If `Nᗮ / N` has dimension at least two,
Lie--Kolchin gives a vector `v ∈ Nᗮ \ N` on which the group acts through a character `χ`
modulo `N`. If `v` is isotropic, `N + k v` is a larger invariant isotropic subspace. Otherwise
invariance of the form gives `χ² = 1`, and a character of finite order of a reduced connected group
is trivial (`IsGroupLikeElem.eq_one_of_pow_eq_one`), so `v` is fixed modulo `N`. Repeating the step
in `(N + k v)ᗮ` gives either an isotropic weight vector or a second fixed vector `v'`, orthogonal to
`v` and not isotropic; then a combination `v + λ v'` with `λ² = -B(v, v) / B(v', v')` is an
isotropic fixed vector modulo `N`. Either way `N` was not maximal.

Invariant subspaces are recognized through the action of rational points
(`TauCeti.Subcomodule.ofBasePointsStable`), which suffices for reduced groups of finite type.
Lie--Kolchin modulo a subrepresentation is
`TauCeti.Comodule.exists_weightVector_mod_of_isSolvable`, shared with the alternating case.

## Main declarations

* `LinearMap.BilinForm.IsSymm.exists_subcomodule_le_orthogonal_of_isSolvable`: an invariant
  isotropic subrepresentation `N` with `dim Nᗮ ≤ dim N + 1`, for a possibly degenerate form.
* `LinearMap.BilinForm.IsSymm.exists_maximal_isotropic_subcomodule_of_isSolvable`: for a
  nondegenerate form, an invariant isotropic subrepresentation `N` with `dim M ≤ 2 dim N + 1`.

## References

The plan, a maximal invariant isotropic subspace enlarged by Lie--Kolchin applied to `Nᗮ / N`,
is that of the alternating case in `TauCeti.Algebra.AlgebraicGroup.Solvable.Lagrangian`. For the
Lie--Kolchin theorem itself:

* J. E. Humphreys, *Linear Algebraic Groups*, Graduate Texts in Mathematics 21 (1975), §17.6.
* A. Borel, *Linear Algebraic Groups*, 2nd ed., Graduate Texts in Mathematics 126 (1991), §10.5.
-/

public section

open TauCeti
open scoped TensorProduct

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {k H M : Type*} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [IsReduced H] [ConnectedSpace (PrimeSpectrum H)]
  [Group.IsSolvable (WithConv (H →ₐ[k] k))]
  [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M]

omit [Group.IsSolvable (WithConv (H →ₐ[k] k))] [FiniteDimensional k M] in
/-- **A non-isotropic weight vector modulo an isotropic subrepresentation has trivial weight.**
If `v ⊥ N`, `B(v, v) ≠ 0`, and every rational point moves `v` to `χ(g) v` modulo the isotropic `N`,
then invariance gives `χ² = 1`, so the group-like weight is `1` on a reduced connected group. -/
private theorem forall_sub_mem_of_apply_self_ne_zero {B : BilinForm k M} (hB : B.IsSymm)
    (hinv : Representation.IsInvariantForm (Comodule.basePointsRepresentation (H := H) M) B)
    (N : Subcomodule k H M) (hN : N.toSubmodule ≤ B.orthogonal N.toSubmodule) {v : M}
    (hvN : v ∈ B.orthogonal N.toSubmodule) (hvv : B v v ≠ 0) {c : H} (hc : IsGroupLikeElem k c)
    (hv : ∀ g : WithConv (H →ₐ[k] k),
      Comodule.basePointsRepresentation (H := H) M g v - g.ofConv c • v ∈ N)
    (g : WithConv (H →ₐ[k] k)) :
    Comodule.basePointsRepresentation (H := H) M g v - v ∈ N := by
  -- Every point takes the value `±1` on `c`, by invariance of `B(v, v)`.
  have hsq (g : WithConv (H →ₐ[k] k)) : g.ofConv c * g.ofConv c = 1 := by
    set n := Comodule.basePointsRepresentation (H := H) M g v - g.ofConv c • v
    have hn : n ∈ N := hv g
    have hgv : Comodule.basePointsRepresentation (H := H) M g v = g.ofConv c • v + n := by
      simp only [n, add_sub_cancel]
    have hnn : B n n = 0 := hN hn n hn
    have hvn : B v n = 0 := by rw [hB.eq]; exact hvN n hn
    have hnv : B n v = 0 := hvN n hn
    have h := hinv.apply g v v
    rw [hgv] at h
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hvn,
      hnv, hnn, mul_zero, add_zero] at h
    exact mul_right_cancel₀ hvv (by rw [one_mul, mul_assoc]; exact h)
  -- Hence `c² = 1` in `H`, so `c = 1`.
  have hc2 : c ^ 2 = 1 := TauCeti.eq_of_forall_algHom_apply_eq (k := k) (K := k) fun f ↦ by
    rw [map_pow, map_one, sq]
    exact hsq (WithConv.toConv f)
  have hc1 : c = 1 := hc.eq_one_of_pow_eq_one two_ne_zero hc2
  simpa only [hc1, map_one, one_smul] using hv g

omit [ConnectedSpace (PrimeSpectrum H)] [Group.IsSolvable (WithConv (H →ₐ[k] k))]
  [FiniteDimensional k M] in
/-- An isotropic `w ⊥ N`, not in `N` and moved to a multiple of itself modulo `N` by every rational
point, enlarges `N` to a larger isotropic subrepresentation `N + k w`. -/
private theorem exists_lt_of_weight_vector {B : BilinForm k M} (hB : B.IsSymm)
    (N : Subcomodule k H M) (hN : N.toSubmodule ≤ B.orthogonal N.toSubmodule) {w : M}
    (hwN : w ∈ B.orthogonal N.toSubmodule) (hw : w ∉ N) (hww : B w w = 0)
    {χ : WithConv (H →ₐ[k] k) → k}
    (hχ : ∀ g, Comodule.basePointsRepresentation (H := H) M g w - χ g • w ∈ N) :
    ∃ U : Subcomodule k H M, N.toSubmodule < U.toSubmodule ∧
      U.toSubmodule ≤ B.orthogonal U.toSubmodule := by
  refine ⟨Subcomodule.ofBasePointsStable _
    (Comodule.basePointsRepresentation_mem_sup_span_singleton N hχ), ?_, ?_⟩ <;>
    rw [Subcomodule.ofBasePointsStable_toSubmodule]
  · exact Submodule.lt_sup_iff_notMem.mpr hw
  · exact hB.isRefl.sup_span_singleton_le_orthogonal hN hwN hww

omit [Algebra.FiniteType k H] [IsReduced H] [ConnectedSpace (PrimeSpectrum H)]
  [Group.IsSolvable (WithConv (H →ₐ[k] k))] [FiniteDimensional k M] in
/-- Two orthogonal non-isotropic vectors `v, v' ⊥ N`, both fixed by every rational point modulo `N`,
have an isotropic combination `v + t v'`, again fixed modulo `N` and not in `N`. -/
private theorem exists_isotropic_fixed {B : BilinForm k M} (hB : B.IsSymm)
    (N : Subcomodule k H M) {v v' : M} (hv : v ∈ B.orthogonal N.toSubmodule)
    (hv' : v' ∈ B.orthogonal N.toSubmodule) (hvv : B v v ≠ 0) (hv'v' : B v' v' ≠ 0)
    (hvv' : B v v' = 0)
    (hv1 : ∀ g : WithConv (H →ₐ[k] k),
      Comodule.basePointsRepresentation (H := H) M g v - v ∈ N)
    (hv'1 : ∀ g : WithConv (H →ₐ[k] k),
      Comodule.basePointsRepresentation (H := H) M g v' - v' ∈ N) :
    ∃ w ∈ B.orthogonal N.toSubmodule, w ∉ N ∧ B w w = 0 ∧
      ∀ g : WithConv (H →ₐ[k] k),
        Comodule.basePointsRepresentation (H := H) M g w - (fun _ ↦ (1 : k)) g • w ∈ N := by
  have hv'v : B v' v = 0 := by rw [hB.eq]; exact hvv'
  obtain ⟨t, ht⟩ := IsAlgClosed.isSquare (-(B v v) / B v' v')
  refine ⟨v + t • v', add_mem hv (Submodule.smul_mem _ t hv'), fun hw ↦ hvv ?_, ?_, fun g ↦ ?_⟩
  · have h : B (v + t • v') v = 0 := hv _ hw
    simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hv'v,
      mul_zero, add_zero] using h
  · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hvv',
      hv'v, mul_zero, add_zero, zero_add]
    rw [← mul_assoc, ← ht]
    field_simp
    ring
  · have := add_mem (hv1 g) (N.toSubmodule.smul_mem t (hv'1 g))
    convert this using 1
    simp only [one_smul, map_add, map_smul, smul_sub]
    abel

/-- **Extension step.** An isotropic subrepresentation `N` with `dim Nᗮ ≥ dim N + 2` is properly
contained in a larger isotropic subrepresentation. -/
private theorem exists_isotropic_extension {B : BilinForm k M} (hB : B.IsSymm)
    (hinv : Representation.IsInvariantForm (Comodule.basePointsRepresentation (H := H) M) B)
    (N : Subcomodule k H M) (hN : N.toSubmodule ≤ B.orthogonal N.toSubmodule)
    (hdim : Module.finrank k N.toSubmodule + 2 ≤
      Module.finrank k (B.orthogonal N.toSubmodule)) :
    ∃ U : Subcomodule k H M, N.toSubmodule < U.toSubmodule ∧
      U.toSubmodule ≤ B.orthogonal U.toSubmodule := by
  let O := N.orthogonal B hinv
  have hO : O.toSubmodule = B.orthogonal N.toSubmodule :=
    Subcomodule.orthogonal_toSubmodule N B hinv
  have hNO : N.toSubmodule < O.toSubmodule := by
    rw [hO]
    exact lt_of_le_of_ne hN fun h ↦ by rw [← h] at hdim; omega
  obtain ⟨v, hvO, hvN, c, hc, hv⟩ := Comodule.exists_weightVector_mod_of_isSolvable N O hNO
  have hvO' : v ∈ B.orthogonal N.toSubmodule := by rw [← hO]; exact hvO
  by_cases hvv : B v v = 0
  · exact exists_lt_of_weight_vector hB N hN hvO' hvN hvv hv
  have hv1 := forall_sub_mem_of_apply_self_ne_zero hB hinv N hN hvO' hvv hc hv
  -- Pass to `(N + k v)ᗮ`, which still properly contains `N`.
  let U₁ := Subcomodule.ofBasePointsStable _
    (Comodule.basePointsRepresentation_mem_sup_span_singleton N (χ := fun _ ↦ 1) fun g ↦ by
      simpa only [one_smul] using hv1 g)
  have hU₁ : U₁.toSubmodule = N.toSubmodule ⊔ k ∙ v :=
    Subcomodule.ofBasePointsStable_toSubmodule _ _
  let O' := U₁.orthogonal B hinv
  have hO' : O'.toSubmodule = B.orthogonal (N.toSubmodule ⊔ k ∙ v) := by
    rw [Subcomodule.orthogonal_toSubmodule, hU₁]
  obtain ⟨v', hv'O, hv'N, c', hc', hv'⟩ :=
    Comodule.exists_weightVector_mod_of_isSolvable N O'
      (hO' ▸ hB.isRefl.lt_orthogonal_sup_span_singleton hN hvO' hvv hdim)
  have hv'O'' : v' ∈ B.orthogonal (N.toSubmodule ⊔ k ∙ v) := by rw [← hO']; exact hv'O
  have hv'O' : v' ∈ B.orthogonal N.toSubmodule := B.orthogonal_le le_sup_left hv'O''
  by_cases hv'v' : B v' v' = 0
  · exact exists_lt_of_weight_vector hB N hN hv'O' hv'N hv'v' hv'
  have hv'1 := forall_sub_mem_of_apply_self_ne_zero hB hinv N hN hv'O' hv'v' hc' hv'
  -- An isotropic combination of the two fixed vectors.
  obtain ⟨w, hwO, hwN, hww, hw⟩ := exists_isotropic_fixed hB N hvO' hv'O' hvv hv'v'
    (hv'O'' v (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))) hv1 hv'1
  exact exists_lt_of_weight_vector hB N hN hwO hwN hww hw

/-- **Connected solvable groups preserve an isotropic subspace of corank at most one in its
orthogonal.** A symmetric bilinear form, possibly degenerate, invariant under a reduced connected
solvable affine group over an algebraically closed field, has an invariant isotropic subspace `N`
with `dim Nᗮ ≤ dim N + 1`. -/
theorem IsSymm.exists_subcomodule_le_orthogonal_of_isSolvable {B : BilinForm k M}
    (hB : B.IsSymm)
    (hinv : Representation.IsInvariantForm (Comodule.basePointsRepresentation (H := H) M) B) :
    ∃ N : Subcomodule k H M, N.toSubmodule ≤ B.orthogonal N.toSubmodule ∧
      Module.finrank k (B.orthogonal N.toSubmodule) ≤ Module.finrank k N.toSubmodule + 1 := by
  classical
  let S : Set (Submodule k M) := {W | ∃ N : Subcomodule k H M,
    N.toSubmodule = W ∧ W ≤ B.orthogonal W}
  obtain ⟨W, hW, hmax⟩ := WellFoundedGT.exists_maximal
    (inferInstance : WellFoundedGT (Submodule k M)) S
    ⟨⊥, ⊥, Subcomodule.bot_toSubmodule, bot_le⟩
  obtain ⟨N, rfl, hN⟩ := hW
  refine ⟨N, hN, ?_⟩
  by_contra hlt
  obtain ⟨U, hNU, hU⟩ := exists_isotropic_extension hB hinv N hN (by omega)
  exact hNU.not_ge (hmax ⟨U, rfl, hU⟩ hNU.le)

/-- **Connected solvable groups preserve a maximal isotropic subspace of a nondegenerate symmetric
form.** A representation with a nondegenerate invariant symmetric bilinear form has an invariant
isotropic subspace `N` with `dim M ≤ 2 dim N + 1`; isotropy forces `2 dim N ≤ dim M`. -/
theorem IsSymm.exists_maximal_isotropic_subcomodule_of_isSolvable {B : BilinForm k M}
    (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hinv : Representation.IsInvariantForm (Comodule.basePointsRepresentation (H := H) M) B) :
    ∃ N : Subcomodule k H M, N.toSubmodule ≤ B.orthogonal N.toSubmodule ∧
      Module.finrank k M ≤ 2 * Module.finrank k N.toSubmodule + 1 := by
  obtain ⟨N, hN, hdim⟩ := hB.exists_subcomodule_le_orthogonal_of_isSolvable hinv
  refine ⟨N, hN, ?_⟩
  have := B.finrank_orthogonal hnd N.toSubmodule
  have := Submodule.finrank_le N.toSubmodule
  omega

end LinearMap.BilinForm
