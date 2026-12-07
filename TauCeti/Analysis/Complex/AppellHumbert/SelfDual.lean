/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Frobenius
public import TauCeti.Analysis.Complex.AppellHumbert.Restrict
import TauCeti.Analysis.Complex.AppellHumbert.Torsion.Translation
import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Algebra.Module.ZLattice.BilinFormDual
import TauCeti.LinearAlgebra.BilinearForm.Dual.Lattice
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

/-!
# Theta functions of a self-dual lattice, and the basis of their translates

Let `D = (B, χ)` be an Appell–Humbert datum for a subgroup `M` of a complex normed space `V`, with
Riemann form `E` and twisted translations `T_a` (`TauCeti.AppellHumbertData`), and let `f` be a
theta function of `D`.

**Translates as joint eigenvectors.** For `m ∈ M` the translate `T_a f` is an eigenvector of `T_m`,
with eigenvalue `exp (2πi E (a, m)) χ (m)`
(`TauCeti.AppellHumbertData.twistedTranslate_twistedTranslate_eq_smul_of_mem_thetaSpace`). The
eigenvalues of `T_a f` and `T_b f` agree for all `m` exactly when `a - b` lies in the dual `M^⊥` of
`M` for `E`. So, if `f ≠ 0`, translates by vectors that are pairwise incongruent modulo `M^⊥` are
linearly independent (`TauCeti.AppellHumbertData.linearIndependent_twistedTranslate`).

**Translates span.** Let `L ≤ M` be a full lattice, `E` positive and `f ≠ 0`. The translates of `f`
by the dual `L^⊥` of `L` are theta functions of the restriction of `D` to `L`, and they only
depend on the translation vector modulo `M` up to a scalar. By the irreducibility of the theta
functions under the translations by `L^⊥`, the translates of `f` by vectors meeting every class of
`L^⊥` modulo `M` span the theta functions of the restriction
(`TauCeti.AppellHumbertData.IsPositive.span_twistedTranslate_eq_thetaSpace_restrict`).

**Self-dual lattices.** By Frobenius' dimension formula the theta functions of a positive datum for
a full lattice `M` form a line exactly when `M^⊥ ≤ M`, that is when `M` is its own dual
(`TauCeti.AppellHumbertData.IsPositive.finrank_thetaSpace_eq_one_iff`). In that case the two
statements above say that the translates `T_a ϑ` of a generator `ϑ` of the line, for `a` in a set
of representatives of `L^⊥` modulo `M`, form a basis of the theta functions of the restriction to
`L`, whose dimension is therefore the index of `M` in `L^⊥`
(`TauCeti.AppellHumbertData.IsPositive.finrank_thetaSpace_restrict`). These translates are the
theta coordinates of the torus `V ⧸ L` attached to the self-dual lattice `M`. The normalised
translates `N_a ϑ` (`TauCeti.AppellHumbertData.normalizedTranslate`) are multiples of the `T_a ϑ`
by scalars of absolute value `1`, so the same holds for them.

**Symmetry.** If moreover `χ² = 1`, as for the canonical multiplier
(`TauCeti.AppellHumbertData.semichar_ofCanonicalSemichar_apply_sq_eq_one`), then `z ↦ f (-z)` is a
theta function of `D` whenever `f` is (`TauCeti.AppellHumbertData.comp_neg_mem_thetaSpace`), so on
the line of a self-dual lattice it is `ε f` for a sign `ε`
(`TauCeti.AppellHumbertData.IsPositive.exists_sq_eq_one_and_forall_apply_neg`), and the theta
coordinates satisfy `(N_a f) (-z) = ε (N_(-a) f) (z)`
(`TauCeti.AppellHumbertData.IsPositive.exists_sq_eq_one_and_forall_normalizedTranslate_apply_neg`).

## Main results

* `TauCeti.AppellHumbertData.linearIndependent_twistedTranslate`: translates of a nonzero theta
  function by vectors pairwise incongruent modulo `M^⊥` are linearly independent.
* `TauCeti.AppellHumbertData.IsPositive.span_twistedTranslate_eq_thetaSpace_restrict`: for a
  positive datum and a full lattice `L ≤ M`, translates of a nonzero theta function by vectors of
  `L^⊥` meeting every class modulo `M` span the theta functions of the restriction to `L`.
* `TauCeti.AppellHumbertData.IsPositive.finrank_thetaSpace_eq_one_iff`: the theta functions of a
  positive datum for a full lattice `M` form a line if and only if `M^⊥ ≤ M`.
* `TauCeti.AppellHumbertData.IsPositive.finrank_thetaSpace_restrict`: if `M^⊥ ≤ M`, the theta
  functions of the restriction to a full lattice `L ≤ M` have dimension `[L^⊥ : M]`.
* `TauCeti.AppellHumbertData.IsPositive.exists_sq_eq_one_and_forall_apply_neg`,
  `TauCeti.AppellHumbertData.IsPositive.exists_sq_eq_one_and_forall_normalizedTranslate_apply_neg`:
  if `M^⊥ ≤ M` and `χ² = 1`, a sign `ε` has `f (-z) = ε f (z)` and
  `(N_a f) (-z) = ε (N_(-a) f) (z)` for all theta functions `f`.

## References

* Compare `New.ThetaTori.PeriodMap.exists_generator_thetaSpace`,
  `New.ThetaTori.PeriodMap.thetaCoord` and `New.ThetaTori.PeriodMap.exists_thetaCoord_sign_smul`
  (`Lib/Shimura/ThetaModuli/PELThetaTori`, in the folder `grh` of
  https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  Apache 2.0, Copyright 2026 Anthropic, PBC), cited for the theta coordinates of a polarised
  period map; this file is about any Appell–Humbert datum for a self-dual lattice.
* D. Mumford, *On the equations defining abelian varieties I*, Invent. Math. 1 (1966), 287–354,
  for theta structures and the Heisenberg group of a line bundle.
* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren 302, Springer, 2004,
  Chapters 3 and 6.
-/

public section

open Complex Module Set
open scoped Real

namespace TauCeti.AppellHumbertData

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L M : Submodule ℤ V}
  {D : AppellHumbertData M} {f : V → ℂ}

/-! ### Translates of a theta function as joint eigenvectors -/

/-- **Independence of the translates.** Twisted translates of a nonzero theta function `f` of a
datum for `M`, by vectors `a i` that are pairwise incongruent modulo the dual `M^⊥` of `M` for the
Riemann form, are linearly independent: they are joint eigenvectors of the translations by `M`
with pairwise distinct systems of eigenvalues. -/
theorem linearIndependent_twistedTranslate (hf : f ∈ D.thetaSpace) (hf_ne : f ≠ 0) {ι : Type*}
    {a : ι → V} (ha : ∀ i j, a i - a j ∈ D.riemannForm.dualSubmodule M → i = j) :
    LinearIndependent ℂ fun i ↦ D.twistedTranslate (a i) f := by
  have he : Function.Injective fun (i : ι) (m : M) ↦ (D.riemannChar (a i) m : ℂ) * D.semichar m :=
    fun i j hij ↦ ha i j (D.riemannChar_eq_one_iff.mp (DFunLike.ext _ _ fun m ↦ by
      have h : D.riemannChar (a i) m = D.riemannChar (a j) m :=
        Circle.ext (mul_right_cancel₀ (Circle.coe_ne_zero _) (congrFun hij m))
      simp [sub_eq_add_neg, h]))
  refine ((iSupIndep_iInf_eigenspace fun m : M ↦ D.twistedTranslate (m : V)).comp
    he).linearIndependent _ (fun i ↦ ?_) fun i h0 ↦ hf_ne ?_
  · simp only [Function.comp_apply, Submodule.mem_iInf, End.mem_eigenspace_iff]
    exact fun m ↦ twistedTranslate_twistedTranslate_eq_smul_of_mem_thetaSpace hf m (a i)
  · simpa using congrArg (D.twistedTranslate (-a i)) h0

/-! ### Translates span the theta functions of a sublattice -/

/-- **The translates span.** Let `D` be a positive datum for `M`, `L ≤ M` a full lattice and `f` a
nonzero theta function of `D`. If the vectors `a i` lie in the dual `L^⊥` of `L` for the Riemann
form and meet every class of `L^⊥` modulo `M`, then the twisted translates `T_(a i) f` span the
theta functions of the restriction of `D` to `L`. -/
theorem IsPositive.span_twistedTranslate_eq_thetaSpace_restrict [FiniteDimensional ℂ V]
    [DiscreteTopology L] [IsZLattice ℝ L] (hD : D.IsPositive) (h : L ≤ M) (hf : f ∈ D.thetaSpace)
    (hf_ne : f ≠ 0) {ι : Type*} {a : ι → V}
    (ha_mem : ∀ i, a i ∈ D.riemannForm.dualSubmodule L)
    (ha : ∀ x ∈ D.riemannForm.dualSubmodule L, ∃ i, x - a i ∈ M) :
    Submodule.span ℂ (range fun i ↦ D.twistedTranslate (a i) f) = (D.restrict h).thetaSpace := by
  have hf' : f ∈ (D.restrict h).thetaSpace := D.thetaSpace_le_thetaSpace_restrict h hf
  refine le_antisymm (Submodule.span_le.mpr (range_subset_iff.mpr fun i ↦ ?_)) ?_
  · rw [← D.twistedTranslate_restrict h]
    exact twistedTranslate_mem_thetaSpace_of_mem_dualSubmodule
      (by rw [riemannForm_restrict]; exact ha_mem i) hf'
  · refine ((isPositive_restrict_iff h).mpr hD).thetaSpace_le_of_twistedTranslate_mem hf' hf_ne _
      fun x hx ↦ ?_
    rw [riemannForm_restrict] at hx
    obtain ⟨i, hi⟩ := ha x hx
    -- `T_x f` is a multiple of `T_(a i) f`, as `x - a i` is a period of `f`.
    have hx' : x = a i + ((⟨x - a i, hi⟩ : M) : V) := (add_sub_cancel (a i) x).symm
    rw [twistedTranslate_restrict, hx', twistedTranslate_add_eq_smul_of_mem_thetaSpace hf]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

/-! ### Self-dual lattices -/

/-- **The theta functions of a self-dual lattice form a line.** For a positive datum for a full
lattice `M`, the space of theta functions has dimension `1` if and only if the dual `M^⊥` of `M`
for the Riemann form lies in `M`, that is `M^⊥ = M`. -/
theorem IsPositive.finrank_thetaSpace_eq_one_iff [FiniteDimensional ℂ V] [DiscreteTopology M]
    [IsZLattice ℝ M] (hD : D.IsPositive) :
    finrank ℂ D.thetaSpace = 1 ↔ D.riemannForm.dualSubmodule M ≤ M := by
  rw [← Submodule.toAddSubgroup_le, ← AddSubgroup.relIndex_eq_one, ← hD.finrank_thetaSpace_sq]
  simp

/-- Twisting a positive datum by a unitary character does not change whether its theta functions
form a line: the Riemann form, hence the condition `M^⊥ ≤ M`, is unchanged. -/
theorem IsPositive.finrank_thetaSpace_add_ofAddChar_eq_one_iff [FiniteDimensional ℂ V]
    [DiscreteTopology M] [IsZLattice ℝ M] (hD : D.IsPositive) (ψ : AddChar M Circle) :
    finrank ℂ (D + ofAddChar ψ).thetaSpace = 1 ↔ finrank ℂ D.thetaSpace = 1 := by
  rw [(hD.add_ofAddChar ψ).finrank_thetaSpace_eq_one_iff, hD.finrank_thetaSpace_eq_one_iff,
    map_add, riemannForm_ofAddChar, add_zero]

/-- **The dimension of the theta functions of a sublattice of a self-dual lattice.** Let `D` be a
positive datum for `M` with `M^⊥ ≤ M`, the dual for the Riemann form, and let `L ≤ M` be a full
lattice; then `M`, which lies between `L` and `L^⊥`, is a full lattice as well. The theta functions
of the restriction of `D` to `L` have dimension `[L^⊥ : M]`. -/
theorem IsPositive.finrank_thetaSpace_restrict [FiniteDimensional ℂ V] [DiscreteTopology L]
    [IsZLattice ℝ L] (hD : D.IsPositive) (hM : D.riemannForm.dualSubmodule M ≤ M) (h : L ≤ M) :
    finrank ℂ (D.restrict h).thetaSpace =
      M.toAddSubgroup.relIndex (D.riemannForm.dualSubmodule L).toAddSubgroup := by
  -- `M` lies between `L` and its dual `L^⊥`, which is discrete, so `M` is a full lattice.
  have hML : M ≤ D.riemannForm.dualSubmodule L :=
    D.le_dualSubmodule.trans (D.riemannForm.dualSubmodule_anti h)
  have : DiscreteTopology M := DiscreteTopology.of_subset
    (D.riemannForm.discreteTopology_dualSubmodule hD.nondegenerate L) hML
  have : IsZLattice ℝ M := IsZLattice.of_le h
  -- The translates of a nonzero theta function `f` of `D` by representatives `a q` of the classes
  -- `q` of `L^⊥` modulo `M` are a basis of the theta functions of the restriction.
  obtain ⟨f, hf, hf_ne⟩ := hD.exists_mem_thetaSpace_ne_zero
  let Q := D.riemannForm.dualSubmodule L ⧸
    (M.submoduleOf (D.riemannForm.dualSubmodule L)).toAddSubgroup
  let a : Q → V := fun q ↦ (q.out : D.riemannForm.dualSubmodule L)
  have ha_sub (x y : D.riemannForm.dualSubmodule L) :
      (QuotientAddGroup.mk x : Q) = QuotientAddGroup.mk y ↔ (x : V) - y ∈ M := by
    simp [QuotientAddGroup.eq_iff_sub_mem, Submodule.submoduleOf]
  have hli : LinearIndependent ℂ fun q ↦ D.twistedTranslate (a q) f :=
    linearIndependent_twistedTranslate hf hf_ne fun q q' hq ↦ by
      simpa using (ha_sub q.out q'.out).mpr (hM hq)
  have hspan := hD.span_twistedTranslate_eq_thetaSpace_restrict h hf hf_ne (a := a)
    (fun q ↦ q.out.property) fun x hx ↦ ⟨QuotientAddGroup.mk ⟨x, hx⟩,
      (ha_sub ⟨x, hx⟩ _).mp (QuotientAddGroup.out_eq' _).symm⟩
  rw [← hspan, finrank_eq_nat_card_basis (Basis.span hli)]
  exact Submodule.natCard_quotient_submoduleOf M (D.riemannForm.dualSubmodule L)

/-! ### Symmetry -/

/-- **The sign of a self-dual lattice.** Let `D` be a positive datum for a full lattice `M` with
`M^⊥ ≤ M`, the dual for the Riemann form, whose semicharacter has square `1`. Then there is a sign
`ε` such that every theta function `f` of `D` satisfies `f (-z) = ε f (z)`. -/
theorem IsPositive.exists_sq_eq_one_and_forall_apply_neg [FiniteDimensional ℂ V]
    [DiscreteTopology M] [IsZLattice ℝ M] (hD : D.IsPositive)
    (hM : D.riemannForm.dualSubmodule M ≤ M) (hχ : ∀ m : M, D.semichar m ^ 2 = 1) :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ f ∈ D.thetaSpace, ∀ z : V, f (-z) = ε * f z := by
  obtain ⟨g, hg_ne, hg⟩ := finrank_eq_one_iff'.mp (hD.finrank_thetaSpace_eq_one_iff.mpr hM)
  -- The reflection of the generator `g` is a multiple `ε • g` of `g`.
  obtain ⟨ε, hε⟩ := hg ⟨_, comp_neg_mem_thetaSpace hχ g.property⟩
  have hε' (z : V) : (g : V → ℂ) (-z) = ε * (g : V → ℂ) z :=
    (congrFun (congrArg Subtype.val hε) z).symm
  refine ⟨ε, ?_, fun f hf z ↦ ?_⟩
  · obtain ⟨z, hz⟩ : ∃ z, (g : V → ℂ) z ≠ 0 := by
      by_contra! h0
      exact hg_ne (Subtype.ext (funext h0))
    have h := hε' (-z)
    rw [neg_neg, hε' z, ← mul_assoc, ← sq] at h
    exact (mul_right_cancel₀ hz (by rw [one_mul, ← h])).symm
  · obtain ⟨c, hc⟩ := hg ⟨f, hf⟩
    obtain rfl : f = c • (g : V → ℂ) := (congrArg Subtype.val hc).symm
    simp [hε', mul_left_comm]

/-- **The theta coordinates of a self-dual lattice under `z ↦ -z`.** Let `D` be a positive datum
for a full lattice `M` with `M^⊥ ≤ M`, the dual for the Riemann form, whose semicharacter has
square `1`. Then there is a sign `ε` such that the normalised translates of every theta function
`f` of `D` satisfy `(N_a f) (-z) = ε (N_(-a) f) (z)`, for every `b`. For `b = 0` the normalised
translations are the twisted translations. -/
theorem IsPositive.exists_sq_eq_one_and_forall_normalizedTranslate_apply_neg
    [FiniteDimensional ℂ V] [DiscreteTopology M] [IsZLattice ℝ M] (hD : D.IsPositive)
    (hM : D.riemannForm.dualSubmodule M ≤ M) (hχ : ∀ m : M, D.semichar m ^ 2 = 1) :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ f ∈ D.thetaSpace, ∀ (b : V →L[ℂ] V) (a z : V),
      D.normalizedTranslate b a f (-z) = ε * D.normalizedTranslate b (-a) f z := by
  obtain ⟨ε, hε, h⟩ := hD.exists_sq_eq_one_and_forall_apply_neg hM hχ
  refine ⟨ε, hε, fun f hf b a z ↦ ?_⟩
  have hf' : (fun w ↦ f (-w)) = ε • f := funext (h f hf)
  rw [← normalizedTranslate_neg_comp_neg, hf']
  simp [-normalizedTranslate_apply]

end TauCeti.AppellHumbertData
