/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut
import TauCeti.LinearAlgebra.RootSystem.Base.CorootBasis
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Finite
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.Isomorphism.SimpleRoots

/-!
# Isomorphisms of semisimple root data and Cartan matrices

Let `P` and `Q` be finite crystallographic root pairings over a domain `R` of characteristic zero,
with bases `b` and `c`. An isomorphism `P ≃ Q` which carries `b` to `c` gives a bijection `e` of the
simple roots which preserves the Cartan matrix. This file studies the converse when `P` and `Q` are
semisimple, that is, when no nonzero weight is killed by every coroot (`P.corootKer = ⊥`).

A weight of a semisimple `P` is determined by its values on the simple coroots, so the weights form
a submodule of `b.support → R`, the range of `RootPairing.Base.simpleCorootEval`. The bijection `e`
comes from an isomorphism, which is then unique, exactly when it preserves the Cartan matrix and
matches these submodules (`RootPairing.Base.existsUnique_equiv_indexEquiv_eq_iff`). Over `ℤ` the
second condition distinguishes root data with the same Cartan matrix, such as those of `SL₂` and
`PGL₂`. It holds automatically in the two extreme cases: if the roots of `P` and of `Q` span the
weights (adjoint root data), and if the coroots span the coweights (simply connected root data).

For a reduced root system both spanning conditions hold, and the isomorphism is Mathlib's
`RootPairing.Base.equivOfCartanMatrixEq`. Over `ℤ` the adjoint and the simply connected root data
are usually not root systems in this sense.

## Main definitions

* `RootPairing.Base.basedAutEquivMatrixSymmetryGroup`: the based automorphisms of an adjoint or
  simply connected root datum are the symmetries of its Cartan matrix.

## Main results

* `RootPairing.Base.existsUnique_equiv_indexEquiv_eq_iff`: the bijections of the simple roots which
  come from an isomorphism.
* `RootPairing.Base.existsUnique_equiv_of_rootSpan_eq_top` and
  `RootPairing.Base.existsUnique_equiv_of_corootSpan_eq_top`: adjoint and simply connected root data
  are determined by their Cartan matrices.
* `RootPairing.Base.mem_range_basedAutSupportPerm_iff`: the permutations of the simple roots given
  by based automorphisms of a semisimple root datum.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1.5 and §1.9.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed., §7.4 and §9.6.
-/

public section

open Module Submodule

namespace RootPairing.Base

variable {ι ι₂ R M N M₂ N₂ : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂}

section Equiv

variable [CharZero R] [IsDomain R] [Finite ι] [Finite ι₂] [P.IsCrystallographic]
  [Q.IsCrystallographic]

/-- **Isomorphisms of semisimple root data in terms of the simple roots.** A bijection `e` of the
simple roots extends to exactly one isomorphism precisely when it preserves the Cartan matrix and
matches the weights of `Q` with those of `P`, each embedded by its values on the simple coroots. -/
theorem existsUnique_equiv_indexEquiv_eq_iff (b : P.Base) (c : Q.Base) (hP : P.corootKer = ⊥)
    (hQ : Q.corootKer = ⊥) (e : b.support ≃ c.support) :
    (∃! g : P.Equiv Q, ∀ i : b.support, g.indexEquiv i = e i) ↔
      (∀ i j, c.cartanMatrix (e i) (e j) = b.cartanMatrix i j) ∧
        (LinearMap.range c.simpleCorootEval).map (LinearMap.funLeft R R e) =
          LinearMap.range b.simpleCorootEval := by
  constructor
  · rintro ⟨g, hg, -⟩
    refine ⟨b.cartanMatrixIn_apply_eq_of_indexEquiv_eq ℤ c g.toHom hg, ?_⟩
    rw [← LinearMap.range_comp, ← LinearMap.range_comp_of_range_eq_top _ g.weightEquiv.range]
    congr 1
    ext x i
    simp [← hg, g.toHom.coroot'_weightMap]
  · rintro ⟨hcartan, hrange⟩
    -- Weights correspond if they have the same values on corresponding simple coroots.
    let u := b.simpleCorootEval
    let v := LinearMap.funLeft R R e ∘ₗ c.simpleCorootEval
    have hv_apply (y : M₂) (i : b.support) : v y i = Q.coroot' (e i) y := by
      rw [LinearMap.comp_apply, LinearMap.funLeft_apply, c.simpleCorootEval_apply]
    have hu : Function.Injective u := b.simpleCorootEval_injective_iff.mpr hP
    have hv : Function.Injective v :=
      (LinearMap.funLeft_injective_of_surjective R R e e.surjective).comp
        (c.simpleCorootEval_injective_iff.mpr hQ)
    have huv : LinearMap.range u = LinearMap.range v := by rw [LinearMap.range_comp, hrange]
    let f : M ≃ₗ[R] M₂ := (LinearEquiv.ofInjective u hu).trans
      ((LinearEquiv.ofEq _ _ huv).trans (LinearEquiv.ofInjective v hv).symm)
    have hf (x : M) : v (f x) = u x := by
      rw [← LinearEquiv.ofInjective_apply (h := hv)]
      simp [f]
    have hroot (i : b.support) : f (P.root i) = Q.root (e i) := by
      refine hv ((hf _).trans (funext fun j ↦ ?_))
      rw [b.simpleCorootEval_apply, hv_apply, b.root_coroot'_eq_cartanMatrix,
        c.root_coroot'_eq_cartanMatrix, hcartan]
    have hcoroot (i : b.support) (x : M) : Q.coroot' (e i) (f x) = P.coroot' i x := by
      rw [← hv_apply, hf, b.simpleCorootEval_apply]
    exact ⟨b.equivOfSimple c f e hroot hcoroot, b.indexEquiv_equivOfSimple_apply c f e _ _,
      fun g hg ↦ b.equiv_ext hP fun i hi ↦
        (hg ⟨i, hi⟩).trans (b.indexEquiv_equivOfSimple_apply c f e hroot hcoroot ⟨i, hi⟩).symm⟩

/-- **Root data whose roots span the weights are determined by their Cartan matrices.** Let the
roots of `P` and of `Q` span the weights, as for adjoint root data. Then every bijection of the
simple roots which preserves the Cartan matrix extends to exactly one isomorphism. -/
theorem existsUnique_equiv_of_rootSpan_eq_top (b : P.Base) (c : Q.Base) (hP : P.rootSpan R = ⊤)
    (hQ : Q.rootSpan R = ⊤) (e : b.support ≃ c.support)
    (he : ∀ i j, c.cartanMatrix (e i) (e j) = b.cartanMatrix i j) :
    ∃! g : P.Equiv Q, ∀ i : b.support, g.indexEquiv i = e i := by
  refine (b.existsUnique_equiv_indexEquiv_eq_iff c
    (P.corootKer_eq_bot_of_rootSpan_eq_top_or_corootSpan_eq_top (.inl hP))
    (Q.corootKer_eq_bot_of_rootSpan_eq_top_or_corootSpan_eq_top (.inl hQ)) e).mpr ⟨he, ?_⟩
  rw [b.range_simpleCorootEval_eq_span hP, c.range_simpleCorootEval_eq_span hQ, map_span,
    ← Set.range_comp, ← e.surjective.range_comp]
  congr! 3 with i
  ext j
  simp [he]

/-- **Root data whose coroots span the coweights are determined by their Cartan matrices.** Let the
coroots of `P` and of `Q` span the coweights, as for simply connected root data. Then every
bijection of the simple roots which preserves the Cartan matrix extends to exactly one
isomorphism. -/
theorem existsUnique_equiv_of_corootSpan_eq_top (b : P.Base) (c : Q.Base)
    (hP : P.corootSpan R = ⊤) (hQ : Q.corootSpan R = ⊤) (e : b.support ≃ c.support)
    (he : ∀ i j, c.cartanMatrix (e i) (e j) = b.cartanMatrix i j) :
    ∃! g : P.Equiv Q, ∀ i : b.support, g.indexEquiv i = e i := by
  refine (b.existsUnique_equiv_indexEquiv_eq_iff c
    (P.corootKer_eq_bot_of_rootSpan_eq_top_or_corootSpan_eq_top (.inr hP))
    (Q.corootKer_eq_bot_of_rootSpan_eq_top_or_corootSpan_eq_top (.inr hQ)) e).mpr ⟨he, ?_⟩
  rw [b.range_simpleCorootEval_eq_top hP, c.range_simpleCorootEval_eq_top hQ, Submodule.map_top,
    LinearMap.range_eq_top]
  exact LinearMap.funLeft_surjective_of_injective R R e e.injective

end Equiv

section BasedAut

variable {b : P.Base}

/-- A permutation of the simple roots of a semisimple root datum is given by a based automorphism
exactly when it extends to exactly one automorphism of the root datum. -/
theorem mem_range_basedAutSupportPerm_iff_existsUnique (hP : P.corootKer = ⊥)
    {σ : Equiv.Perm b.support} :
    σ ∈ b.basedAutSupportPerm.range ↔ ∃! g : P.Aut, ∀ i : b.support, g.indexEquiv i = σ i := by
  refine ⟨?_, fun ⟨g, hg, _⟩ ↦ ?_⟩
  · rintro ⟨δ, rfl⟩
    exact ⟨δ, fun i ↦ (coe_basedAutSupportPerm_apply δ i).symm, fun g hg ↦
      b.equiv_ext hP fun i hi ↦ (hg ⟨i, hi⟩).trans (coe_basedAutSupportPerm_apply δ ⟨i, hi⟩)⟩
  · refine ⟨⟨g, mem_basedAut_iff_forall_mem_support.mpr fun i hi ↦ ?_⟩, _root_.Equiv.ext fun i ↦ ?_⟩
    · rw [hg ⟨i, hi⟩]
      exact (σ ⟨i, hi⟩).property
    · exact Subtype.ext ((coe_basedAutSupportPerm_apply _ i).trans (hg i))

variable [CharZero R] [IsDomain R] [Finite ι] [P.IsCrystallographic]

/-- **The permutations of the simple roots given by based automorphisms.** For a semisimple root
datum they are the symmetries of the Cartan matrix which preserve the weights, embedded by their
values on the simple coroots. -/
theorem mem_range_basedAutSupportPerm_iff (hP : P.corootKer = ⊥) {σ : Equiv.Perm b.support} :
    σ ∈ b.basedAutSupportPerm.range ↔ σ ∈ TauCeti.matrixSymmetryGroup b.cartanMatrix ∧
      (LinearMap.range b.simpleCorootEval).map (LinearMap.funLeft R R σ) =
        LinearMap.range b.simpleCorootEval := by
  rw [mem_range_basedAutSupportPerm_iff_existsUnique hP,
    b.existsUnique_equiv_indexEquiv_eq_iff b hP hP σ, TauCeti.mem_matrixSymmetryGroup_iff,
    ← Matrix.ext_iff]
  simp only [Matrix.submatrix_apply]

/-- For an adjoint or simply connected root datum, every symmetry of the Cartan matrix is given by a
based automorphism. -/
theorem range_basedAutSupportPerm (h : P.rootSpan R = ⊤ ∨ P.corootSpan R = ⊤) :
    b.basedAutSupportPerm.range = TauCeti.matrixSymmetryGroup b.cartanMatrix := by
  refine le_antisymm ?_ fun σ hσ ↦ ?_
  · rintro _ ⟨δ, rfl⟩
    exact basedAutSupportPerm_mem_matrixSymmetryGroup δ
  · rw [TauCeti.mem_matrixSymmetryGroup_iff, ← Matrix.ext_iff] at hσ
    simp only [Matrix.submatrix_apply] at hσ
    exact (mem_range_basedAutSupportPerm_iff_existsUnique
      (P.corootKer_eq_bot_of_rootSpan_eq_top_or_corootSpan_eq_top h)).mpr <| h.elim
        (fun h ↦ b.existsUnique_equiv_of_rootSpan_eq_top b h h σ hσ)
        fun h ↦ b.existsUnique_equiv_of_corootSpan_eq_top b h h σ hσ

/-- **The based automorphisms of an adjoint or simply connected root datum are the symmetries of its
Cartan matrix.** -/
noncomputable def basedAutEquivMatrixSymmetryGroup (b : P.Base)
    (h : P.rootSpan R = ⊤ ∨ P.corootSpan R = ⊤) :
    b.basedAut ≃* TauCeti.matrixSymmetryGroup b.cartanMatrix :=
  (MonoidHom.ofInjective (basedAutSupportPerm_injective
    (P.corootKer_eq_bot_of_rootSpan_eq_top_or_corootSpan_eq_top h))).trans
    (MulEquiv.subgroupCongr (range_basedAutSupportPerm h))

/-- The symmetry of the Cartan matrix attached to a based automorphism is its permutation of the
simple roots. -/
@[simp]
theorem coe_basedAutEquivMatrixSymmetryGroup_apply (h : P.rootSpan R = ⊤ ∨ P.corootSpan R = ⊤)
    (δ : b.basedAut) :
    (b.basedAutEquivMatrixSymmetryGroup h δ : Equiv.Perm b.support) = b.basedAutSupportPerm δ := by
  rw [basedAutEquivMatrixSymmetryGroup, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    MonoidHom.ofInjective_apply]

/-- The based automorphism attached to a symmetry of the Cartan matrix permutes the simple roots by
that symmetry. -/
@[simp]
theorem basedAutSupportPerm_basedAutEquivMatrixSymmetryGroup_symm
    (h : P.rootSpan R = ⊤ ∨ P.corootSpan R = ⊤)
    (σ : TauCeti.matrixSymmetryGroup b.cartanMatrix) :
    b.basedAutSupportPerm ((b.basedAutEquivMatrixSymmetryGroup h).symm σ) = σ := by
  rw [← coe_basedAutEquivMatrixSymmetryGroup_apply h, MulEquiv.apply_symm_apply]

end BasedAut

end RootPairing.Base
