/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.PositiveMonoid
public import TauCeti.NumberTheory.HeckeRing.DoubleCosetSpan.Mul
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.GroupTheory.Commensurable
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.IwahoriFactorization
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.DiscreteValuationRing
import TauCeti.NumberTheory.HeckeRing.CartanDecomposition
import TauCeti.Order.Monotone.Factorization

/-!
# The Hecke ring of a principal congruence subgroup of `GL_n`

Let `R` be a commutative ring with fraction field `K`, and `J` an ideal of `R`. Write `K_J` for the
image in `GL_ι(K)` of the principal congruence subgroup of level `J`, that is, of the kernel of
`GL_ι(R) → GL_ι(R ⧸ J)`. If `R` has finite quotients, every element of `GL_ι(K)` commensurates
`K_J`, so the Hecke ring `H` of `(GL_ι(K), K_J)` is defined over every commutative semiring `A`.

Let `R` be a discrete valuation ring with finite residue field, for instance the ring of integers of
a nonarchimedean local field, and let `J` be a nonzero proper ideal. Then `H` is a finite sum
`∑ uᵢ C vⱼ`, where `C` is a finitely generated commutative subalgebra. This is the structural result
behind uniform admissibility, which is deduced from it in
`TauCeti.RepresentationTheory.Smooth.Admissible.GeneralLinear`.

The decomposition is that of `TauCeti.NumberTheory.HeckeRing.CartanDecomposition` for
`K₀ = GL_ι(R)`, `D = {1}` and the monoid `S` of the matrices `diag(ϖ ^ a i)` with `a` decreasing for
an ordering of `ι`. The elements of `S` are contracting for `K_J` and the unipotent upper triangular
matrices, because `K_J` has an Iwahori factorization
(`TauCeti.positiveCocharacterSubmonoid_le_contractingSubmonoid_map_ker`), and
`GL_ι(K) = K₀ S K₀` by the Cartan decomposition.

## Main results

* `HeckeRing.GLn.commensurable_map_ker_integralGL`, `HeckeRing.GLn.commensurator_map_ker_eq_top`:
  `K_J` is commensurable with `GL_ι(R)` if `R ⧸ J` is finite, and is commensurated by `GL_ι(K)` if
  `R` has finite quotients.
* `HeckeRing.GLn.isHeckeTriple_map_ker`: the resulting `IsHeckeTriple` instance.
* `HeckeRing.GLn.integralGL_mul_positiveCocharacterSubmonoid_mul_integralGL`: the Cartan
  decomposition `GL_ι(K) = K₀ S K₀`, for every ordering of `ι`.
* `HeckeRing.GLn.exists_finite_span_mul_adjoin_mul_span_eq_top`: the decomposition
  `H = ∑ uᵢ C vⱼ`.

## References

* J. Bernstein, *Representations of `p`-adic groups* (lecture notes by K. E. Rumelhart, Harvard
  University, 1992), Chapter II, §1.1, Theorem 9, and §2.1, Theorem 13.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §§1.4, 4.1.
-/

public section

open DoubleCoset Matrix Subgroup Subgroup.Commensurable TauCeti
open scoped HeckeCosetModule Pointwise

namespace HeckeRing.GLn

variable {R K ι β : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

section CommRing

variable [CommRing K] [Algebra R K]

variable (R K ι) in
/-- If `R ⧸ J` is finite, the image in `GL_ι(K)` of the principal congruence subgroup of level `J`
is commensurable with `GL_ι(R)`. -/
theorem commensurable_map_ker_integralGL (J : Ideal R) [Finite (R ⧸ J)] :
    Commensurable ((GeneralLinearGroup.map (n := ι) (Ideal.Quotient.mk J)).ker.map
      (GeneralLinearGroup.map (algebraMap R K))) (integralGL R K ι) := by
  refine ⟨⟨?_⟩, ⟨by simp [relIndex_eq_one.mpr (map_le_range _ _)]⟩⟩
  rw [integralGL, MonoidHom.range_eq_map, relIndex_map_map, top_sup_eq, relIndex_top_right]
  exact (finiteIndex_of_le le_sup_left).index_ne_zero

end CommRing

section Field

variable [Field K] [Algebra R K] [IsFractionRing R K]

/-- **The Cartan decomposition with an ordered set of exponents.** Let `R` be a discrete valuation
ring with fraction field `K` and uniformizer `π`, and let the injective map `b` order the indices.
Then `GL_ι(K) = GL_ι(R) S GL_ι(R)` for the monoid `S` of the diagonal matrices with entries
`ϖ ^ a (b i)`, where `a` is antitone and `ϖ` is the image of `π`. -/
theorem integralGL_mul_positiveCocharacterSubmonoid_mul_integralGL [IsDomain R]
    [IsDiscreteValuationRing R] [LinearOrder β] {b : ι → β}
    (hb : Function.Injective b) {π : R} {ϖ : Kˣ} (hπ : Irreducible π) (hϖ : algebraMap R K π = ϖ) :
    (integralGL R K ι : Set (GL ι K)) * (positiveCocharacterSubmonoid b ϖ : Set (GL ι K)) *
      (integralGL R K ι : Set (GL ι K)) = Set.univ := by
  refine Set.eq_univ_of_forall fun g ↦ ?_
  -- Enumerate the indices so that `b` is decreasing.
  let e₀ := (Fintype.equivFin ι).symm
  let e := (Tuple.sort (OrderDual.toDual ∘ b ∘ e₀)).trans e₀
  have he : StrictMono (OrderDual.toDual ∘ b ∘ e) :=
    (Tuple.monotone_sort (OrderDual.toDual ∘ b ∘ e₀)).strictMono_of_injective
      (OrderDual.toDual.injective.comp (hb.comp e.injective))
  obtain ⟨a, ha, hg⟩ :=
    exists_monotone_mem_doubleCoset_diagGL_zpow hπ hϖ (GeneralLinearGroup.reindex K e.symm g)
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hxy⟩ := mem_doubleCoset.1 hg
  obtain ⟨a', ha', haa'⟩ := (exists_antitone_comp_eq_iff (b := b) (e := a ∘ e.symm)).2
    fun i j hij ↦ ha (he.le_iff_le.1 (by simpa using hij))
  refine ⟨_, ⟨_, ⟨GeneralLinearGroup.reindex R e x, rfl⟩, _,
    ϖ.blockCocharacter_mem_positiveCocharacterSubmonoid ha', rfl⟩, _,
    ⟨GeneralLinearGroup.reindex R e y, rfl⟩, ?_⟩
  have h : blockCocharacter b ϖ a' =
      GeneralLinearGroup.reindex K e (GeneralLinearGroup.diagonal fun i ↦ ϖ ^ a i) := by
    ext i j
    simp [diagonal_apply, show a' (b i) = a (e.symm i) from congrFun haa' i]
  simp only [h, ← GeneralLinearGroup.reindex_map, ← map_mul, ← hxy]
  ext i j
  simp

variable [Ring.HasFiniteQuotients R] {J : Ideal R}

variable (K ι J) in
/-- If `R` has finite quotients, every element of `GL_ι(K)` commensurates the image of the principal
congruence subgroup of level `J`. This includes the trivial subgroup, of level `J = ⊥`. -/
theorem commensurator_map_ker_eq_top :
    commensurator ((GeneralLinearGroup.map (n := ι) (Ideal.Quotient.mk J)).ker.map
      (GeneralLinearGroup.map (algebraMap R K))) = ⊤ := by
  by_cases hJ : J = ⊥
  · subst hJ
    rw [(MonoidHom.ker_eq_bot_iff _).2 (GeneralLinearGroup.map_injective
      (RingHom.injective_iff_ker_eq_bot _ |>.2 Ideal.mk_ker)), Subgroup.map_bot,
      commensurator_eq_top_iff]
    exact fun g ↦ ⟨by simp⟩
  · have : Finite (R ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient hJ
    rw [(commensurable_map_ker_integralGL R K ι J).eq, commensurator_integralGL_eq_top]

/-- The images of the principal congruence subgroups define Hecke rings of `GL_ι(K)`. -/
instance isHeckeTriple_map_ker : IsHeckeTriple (⊤ : Submonoid (GL ι K))
    ((GeneralLinearGroup.map (n := ι) (Ideal.Quotient.mk J)).ker.map
      (GeneralLinearGroup.map (algebraMap R K)))
    ((GeneralLinearGroup.map (n := ι) (Ideal.Quotient.mk J)).ker.map
      (GeneralLinearGroup.map (algebraMap R K))) :=
  .of_diagonal (fun _ _ ↦ Submonoid.mem_top _) fun g _ ↦
    (commensurator_map_ker_eq_top K ι J).ge (Subgroup.mem_top g)

variable (K ι) in
/-- **The Hecke ring of a principal congruence subgroup of `GL_ι(K)` is a finite sum `∑ uᵢ C vⱼ`.**
Let `R` be a discrete valuation ring with finite quotients and fraction field `K`, and let `J` be a
nonzero proper ideal. Then there are finite sets `u`, `c` and `v` in the Hecke ring over `A` of the
principal congruence subgroup of level `J`, where the elements of `c` commute, such that the Hecke
ring is spanned by the products `uᵢ x vⱼ` with `x` in the subalgebra generated by `c`. -/
theorem exists_finite_span_mul_adjoin_mul_span_eq_top [IsDomain R] [IsDiscreteValuationRing R]
    (A : Type*) [CommSemiring A] (hJ : J ≠ ⊥) (hJ' : J ≠ ⊤) :
    ∃ u c v : Set (𝕋 (⊤ : Submonoid (GL ι K))
      ((GeneralLinearGroup.map (n := ι) (Ideal.Quotient.mk J)).ker.map
        (GeneralLinearGroup.map (algebraMap R K))) A), u.Finite ∧ c.Finite ∧ v.Finite ∧
      c.Pairwise Commute ∧
      Submodule.span A u * Subalgebra.toSubmodule (Algebra.adjoin A c) * Submodule.span A v =
        ⊤ := by
  have : Finite (R ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient hJ
  have := (commensurable_map_ker_integralGL R K ι J).1
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ₀ : algebraMap R K π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hπ.ne_zero
  refine Subgroup.exists_finite_span_mul_adjoin_mul_span_eq_top
    ((normal_subgroupOf_iff_le_normalizer (map_le_range _ _)).1 inferInstance) (D := {1})
    (Set.finite_singleton 1) (by simp [one_mem])
    (fg_positiveCocharacterSubmonoid (Fintype.equivFin ι) (Units.mk0 _ hπ₀))
    (positiveCocharacterSubmonoid_le_contractingSubmonoid_map_ker ?_ (Units.val_mk0 hπ₀).symm)
    (fun s hs t ht ↦ ?_) ?_
  · rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact IsLocalRing.le_maximalIdeal hJ'
  · rw [(commute_of_mem_positiveCocharacterSubmonoid hs ht).eq]
    exact mem_doubleCoset_self _ _ _
  · rw [Set.singleton_one, mul_one]
    exact integralGL_mul_positiveCocharacterSubmonoid_mul_integralGL (Fintype.equivFin ι).injective
      hπ (Units.val_mk0 hπ₀).symm

end Field

end HeckeRing.GLn
