/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Additive

/-!
# Scalar extension and descent of gradings

A right comodule over the additive monoid algebra `k[X]` is an `X`-grading of a `k`-module `V`
(`TauCeti.Comodule.addMonoidAlgebraEquiv`); for `X = ℤ` it is a representation of the
multiplicative group `𝔾_m` on `V`. Extending scalars along `k → K` turns it into a
`K[X]`-comodule on `K ⊗[k] V` (`TauCeti.Comodule.addMonoidAlgebraBaseChange`), whose weight
submodules are the scalar extensions of those of `V`.

Conversely, for a field extension `K / k`, a `K[X]`-comodule on `K ⊗[k] V` is the scalar extension
of a `k[X]`-comodule on `V` exactly when each of its weight submodules is the scalar extension of
a `k`-subspace of `V`; the `k`-subspaces then form an internal direct sum decomposition of `V`.
For `X = ℤ`: a representation of `𝔾_m` over `K` on `K ⊗[k] V` descends to `k`, that is, comes from
a cocharacter of `GL(V)` defined over `k`, exactly when its weight decomposition is the scalar
extension of a `k`-grading of `V`. The descended comodule is unique.

## Main definitions

* `TauCeti.Comodule.addMonoidAlgebraBaseChange`: the scalar extension of a `k[X]`-comodule
  structure on `V` to a `K[X]`-comodule structure on `K ⊗[k] V`.

## Main results

* `TauCeti.Comodule.addWeightSpace_addMonoidAlgebraBaseChange`: the weight submodules of the
  scalar extension are the scalar extensions of the weight submodules.
* `TauCeti.Comodule.addMonoidAlgebraBaseChange_injective`: over a field extension, a comodule is
  determined by its scalar extension.
* `TauCeti.Comodule.exists_eq_addMonoidAlgebraBaseChange_iff`: **descent of gradings**; a
  `K[X]`-comodule on `K ⊗[k] V` is the scalar extension of a `k[X]`-comodule on `V` exactly when
  its weight decomposition is the scalar extension of an internal direct sum decomposition of `V`.
* `TauCeti.Comodule.exists_eq_addMonoidAlgebraBaseChange_iff_forall`: the same, exactly when
  each weight submodule is the scalar extension of a `k`-subspace.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §2, *Homomorphisms `S → GL(V)`*, p. 26, for
  the criterion that a real weight cocharacter is defined over `ℚ` exactly when the weight
  decomposition is.
* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.11 (representations of
  diagonalizable groups as graded modules).
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

section BaseChange

variable {k : Type*} (K : Type*) {X V : Type*} [CommRing k] [CommRing K] [Algebra k K]
  [AddCommMonoid X] [AddCommGroup V] [Module k V]

/-- **The scalar extension of a grading.** A `k[X]`-comodule structure on `V` induces a
`K[X]`-comodule structure on `K ⊗[k] V`: the base-changed comodule over `K ⊗[k] k[X]`, read over
`K[X]` through `K ⊗[k] k[X] ≃ K[X]`. For `X = ℤ`, it is the scalar extension of a representation
of `𝔾_m`. -/
@[instance_reducible]
noncomputable def addMonoidAlgebraBaseChange (c : Comodule k (AddMonoidAlgebra k X) V) :
    Comodule K (AddMonoidAlgebra K X) (K ⊗[k] V) :=
  letI := c
  letI := baseChange (R := k) (H := AddMonoidAlgebra k X) (M := V) K
  Corestrict (AddMonoidAlgebra.scalarTensorBialgEquiv k K (G := X)).toCoalgEquiv.toCoalgHom

variable {K}

/-- The scalar extension of a grading coacts on `a ⊗ v` by extending the coaction of `v`. -/
theorem coact_addMonoidAlgebraBaseChange_tmul (c : Comodule k (AddMonoidAlgebra k X) V)
    (a : K) {x : X} {v : V} (hv : letI := c; v ∈ addWeightSpace k X V x) :
    letI := addMonoidAlgebraBaseChange K c
    coact (R := K) (C := AddMonoidAlgebra K X) (a ⊗ₜ[k] v) =
      (a ⊗ₜ[k] v) ⊗ₜ[K] AddMonoidAlgebra.single x (1 : K) := by
  let := c
  rw [mem_addWeightSpace] at hv
  simp [hv]

/-- **Weight spaces commute with scalar extension**: the `x`-weight submodule of the scalar
extension of a grading of `V` is the scalar extension of the `x`-weight submodule of `V`. -/
theorem addWeightSpace_addMonoidAlgebraBaseChange (c : Comodule k (AddMonoidAlgebra k X) V)
    (x : X) :
    letI := addMonoidAlgebraBaseChange K c
    addWeightSpace K X (K ⊗[k] V) x = (letI := c; addWeightSpace k X V x).baseChange K := by
  classical
  let := c
  let := addMonoidAlgebraBaseChange K c
  -- the scalar extensions of the weight submodules lie in the weight submodules, exhaust
  -- `K ⊗[k] V`, and the weight submodules are independent, so they agree
  have hle : (fun x ↦ (addWeightSpace k X V x).baseChange K) ≤ addWeightSpace K X (K ⊗[k] V) := by
    intro x
    rw [Submodule.baseChange_le_iff_le_comap]
    intro v hv
    simpa only [Submodule.mem_comap, Submodule.restrictScalars_mem, TensorProduct.mk_apply,
      mem_addWeightSpace] using coact_addMonoidAlgebraBaseChange_tmul c (1 : K) hv
  have htop : ⨆ x, (addWeightSpace k X V x).baseChange K = ⊤ := by
    rw [← Submodule.baseChange_iSup, iSup_addWeightSpace_eq_top, Submodule.baseChange_top]
  exact (congrFun (((isInternal_addWeightSpace K X (K ⊗[k] V)).submodule_iSupIndep
    |>.le_iff_eq_of_iSup_eq_top htop).mp hle) x).symm

/-- **Descent of gradings.** A `K[X]`-comodule structure on `K ⊗[k] V` is
the scalar extension of a `k[X]`-comodule structure on `V` exactly when its weight decomposition
is the scalar extension of an internal direct sum decomposition of `V`. For `X = ℤ`: a
representation of `𝔾_m` over `K` on `K ⊗[k] V` comes from one over `k` exactly when its weight
decomposition is the scalar extension of a `k`-grading. -/
theorem exists_eq_addMonoidAlgebraBaseChange_iff [DecidableEq X]
    (c : Comodule K (AddMonoidAlgebra K X) (K ⊗[k] V)) :
    (∃ c₀ : Comodule k (AddMonoidAlgebra k X) V, c = addMonoidAlgebraBaseChange K c₀) ↔
      ∃ U : X → Submodule k V, DirectSum.IsInternal U ∧
        ∀ x, (U x).baseChange K = letI := c; addWeightSpace K X (K ⊗[k] V) x := by
  refine ⟨fun ⟨c₀, hc⟩ ↦ ⟨fun x ↦ letI := c₀; addWeightSpace k X V x,
    letI := c₀; isInternal_addWeightSpace k X V, fun x ↦ ?_⟩, fun ⟨U, hU, hUW⟩ ↦ ?_⟩
  · subst hc
    exact (addWeightSpace_addMonoidAlgebraBaseChange c₀ x).symm
  · refine ⟨hU.addMonoidAlgebraComodule, ?_⟩
    apply (addMonoidAlgebraEquiv K X (K ⊗[k] V)).injective
    refine Subtype.ext (funext fun x ↦ ?_)
    rw [coe_addMonoidAlgebraEquiv_apply, coe_addMonoidAlgebraEquiv_apply,
      addWeightSpace_addMonoidAlgebraBaseChange, hU.addWeightSpace_addMonoidAlgebraComodule,
      hUW]

end BaseChange

section FaithfullyFlat

variable {k K X V : Type*} [CommRing k] [CommRing K] [Algebra k K] [Module.FaithfullyFlat k K]
  [AddCommGroup V] [Module k V]

/-- Along a faithfully flat extension, for instance a field extension, a family of submodules is
an internal direct sum decomposition as soon as its scalar extensions are. -/
theorem _root_.DirectSum.IsInternal.of_baseChange [DecidableEq X] {U : X → Submodule k V}
    (hU : DirectSum.IsInternal fun x ↦ (U x).baseChange K) : DirectSum.IsInternal U := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hU ⊢
  refine ⟨fun x ↦ ?_, Submodule.baseChange_injective (A := K) ?_⟩
  · rw [disjoint_iff, ← le_bot_iff, ← Submodule.baseChange_le_iff (A := K),
      Submodule.baseChange_bot]
    refine (le_inf (Submodule.baseChange_mono K inf_le_left)
      ((Submodule.baseChange_mono K inf_le_right).trans ?_)).trans (disjoint_iff.mp (hU.1 x)).le
    simp only [Submodule.baseChange_iSup, le_rfl]
  · rw [Submodule.baseChange_iSup, hU.2, Submodule.baseChange_top]

variable [AddCommMonoid X]

/-- **A grading is determined by its scalar extension** along a faithfully flat extension, for
instance a field extension. -/
theorem addMonoidAlgebraBaseChange_injective :
    Function.Injective
      (addMonoidAlgebraBaseChange K : Comodule k (AddMonoidAlgebra k X) V → _) := by
  classical
  intro c₁ c₂ h
  apply (addMonoidAlgebraEquiv k X V).injective
  refine Subtype.ext (funext fun x ↦ Submodule.baseChange_injective (A := K) ?_)
  rw [coe_addMonoidAlgebraEquiv_apply, coe_addMonoidAlgebraEquiv_apply,
    ← addWeightSpace_addMonoidAlgebraBaseChange, ← addWeightSpace_addMonoidAlgebraBaseChange, h]

/-- **Descent of gradings, one weight at a time.** Along a faithfully flat extension, for instance
a field extension, a `K[X]`-comodule structure on `K ⊗[k] V` is the scalar extension of a
`k[X]`-comodule structure on `V` exactly when each of its weight submodules is the scalar extension
of a submodule of `V`. -/
theorem exists_eq_addMonoidAlgebraBaseChange_iff_forall
    (c : Comodule K (AddMonoidAlgebra K X) (K ⊗[k] V)) :
    (∃ c₀ : Comodule k (AddMonoidAlgebra k X) V, c = addMonoidAlgebraBaseChange K c₀) ↔
      ∀ x, ∃ U : Submodule k V, U.baseChange K = letI := c; addWeightSpace K X (K ⊗[k] V) x := by
  classical
  rw [exists_eq_addMonoidAlgebraBaseChange_iff]
  refine ⟨fun ⟨U, _, hU⟩ x ↦ ⟨U x, hU x⟩, fun h ↦ ?_⟩
  choose U hU using h
  refine ⟨U, DirectSum.IsInternal.of_baseChange (K := K) ?_, hU⟩
  let := c
  simpa only [hU] using isInternal_addWeightSpace K X (K ⊗[k] V)

end FaithfullyFlat

end TauCeti.Comodule
