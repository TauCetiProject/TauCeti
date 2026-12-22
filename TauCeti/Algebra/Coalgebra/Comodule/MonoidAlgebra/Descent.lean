/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Additive
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.BaseChange
import TauCeti.Algebra.DirectSum.BaseChange

/-!
# Scalar extension and descent of gradings

A right comodule over the additive monoid algebra `k[X]` is an `X`-grading of a `k`-module `V`
(`TauCeti.Comodule.addMonoidAlgebraEquiv`); for `X = ℤ` it is a representation of the
multiplicative group `𝔾_m` on `V`. Extending scalars along `k → K` turns it into a
`K[X]`-comodule on `K ⊗[k] V` (`TauCeti.Comodule.addMonoidAlgebraBaseChange`), whose weight
submodules are the scalar extensions of those of `V`.

Conversely, along any ring map `k → K`, a `K[X]`-comodule on `K ⊗[k] V` is the scalar extension
of a `k[X]`-comodule on `V` exactly when its weight decomposition is the scalar extension of an
internal direct sum decomposition of `V`. For `X = ℤ`: a representation of `𝔾_m` over `K` on
`K ⊗[k] V` descends to `k`, that is, comes from a cocharacter of `GL(V)` defined over `k`, exactly
when its weight decomposition is the scalar extension of a `k`-grading of `V`. Along a faithfully
flat extension, for instance a field extension, it suffices that each weight submodule is the
scalar extension of a `k`-submodule of `V`, and the descended comodule is unique.

The scalar extension of a comodule over the monoid algebra `k[G]` of a commutative monoid `G`,
written multiplicatively, is `TauCeti.Comodule.monoidAlgebraBaseChange`.

## Main definitions

* `TauCeti.Comodule.monoidAlgebraBaseChange`: the scalar extension of a `k[G]`-comodule structure
  on `V` to a `K[G]`-comodule structure on `K ⊗[k] V`, for a commutative monoid `G`.
* `TauCeti.Comodule.addMonoidAlgebraBaseChange`: the scalar extension of a `k[X]`-comodule
  structure on `V` to a `K[X]`-comodule structure on `K ⊗[k] V`.

## Main results

* `TauCeti.Comodule.coact_monoidAlgebraBaseChange_tmul`: the coaction of the scalar extension of a
  `k[G]`-comodule on `a ⊗ v`, for a weight vector `v`.
* `TauCeti.Comodule.weightSpace_monoidAlgebraBaseChange`: the weight submodules of the scalar
  extension of a `k[G]`-comodule are the scalar extensions of the weight submodules.
* `TauCeti.Comodule.addWeightSpace_addMonoidAlgebraBaseChange`: the weight submodules of the
  scalar extension are the scalar extensions of the weight submodules.
* `TauCeti.Comodule.addMonoidAlgebraBaseChange_injective`: along a faithfully flat extension, a
  comodule is determined by its scalar extension.
* `TauCeti.Comodule.exists_eq_addMonoidAlgebraBaseChange_iff`: **descent of gradings**; a
  `K[X]`-comodule on `K ⊗[k] V` is the scalar extension of a `k[X]`-comodule on `V` exactly when
  its weight decomposition is the scalar extension of an internal direct sum decomposition of `V`.
* `TauCeti.Comodule.exists_eq_addMonoidAlgebraBaseChange_iff_forall`: along a faithfully flat
  extension, the same, exactly when each weight submodule is the scalar extension of a
  `k`-submodule.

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

section MonoidAlgebra

variable {k : Type*} (K : Type*) {G V : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K]
  [CommMonoid G] [AddCommMonoid V] [Module k V]

/-- The scalar extension of a comodule over a monoid algebra. A `k[G]`-comodule structure on `V`
induces a `K[G]`-comodule structure on `K ⊗[k] V`: the base-changed comodule over `K ⊗[k] k[G]`,
read over `K[G]` through `K ⊗[k] k[G] ≃ K[G]`. When `G` is a commutative group, it is the scalar
extension of a representation of the diagonalizable group `D(G)`. -/
@[instance_reducible]
noncomputable def monoidAlgebraBaseChange (c : Comodule k (MonoidAlgebra k G) V) :
    Comodule K (MonoidAlgebra K G) (K ⊗[k] V) :=
  letI := c
  letI := baseChange (R := k) (H := MonoidAlgebra k G) (M := V) K
  Corestrict (MonoidAlgebra.scalarTensorBialgEquiv k K (G := G)).toCoalgEquiv.toCoalgHom

/-- The scalar extension of a `k[G]`-comodule is the corestriction of the base-changed comodule
along `K ⊗[k] k[G] ≃ K[G]`. -/
theorem monoidAlgebraBaseChange_def (c : Comodule k (MonoidAlgebra k G) V) :
    monoidAlgebraBaseChange K c =
      (letI := c
       letI := baseChange (R := k) (H := MonoidAlgebra k G) (M := V) K
       Corestrict (MonoidAlgebra.scalarTensorBialgEquiv k K (G := G)).toCoalgEquiv.toCoalgHom) :=
  (rfl)

variable {K}

/-- If `v` has weight `g`, then `a ⊗ v` has weight `g` in the scalar extension: its coaction is
`(a ⊗ v) ⊗ single g 1`. -/
theorem coact_monoidAlgebraBaseChange_tmul (c : Comodule k (MonoidAlgebra k G) V)
    (a : K) {g : G} {v : V} (hv : letI := c; v ∈ weightSpace k G V g) :
    letI := monoidAlgebraBaseChange K c
    coact (R := K) (C := MonoidAlgebra K G) (a ⊗ₜ[k] v) =
      (a ⊗ₜ[k] v) ⊗ₜ[K] MonoidAlgebra.single g (1 : K) := by
  let := c
  rw [mem_weightSpace] at hv
  simp [hv]

/-- If `v` has weight `g`, then `a ⊗ v` has weight `g` in the scalar extension. -/
theorem tmul_mem_weightSpace_monoidAlgebraBaseChange (c : Comodule k (MonoidAlgebra k G) V)
    (a : K) {g : G} {v : V} (hv : letI := c; v ∈ weightSpace k G V g) :
    letI := monoidAlgebraBaseChange K c
    a ⊗ₜ[k] v ∈ weightSpace K G (K ⊗[k] V) g :=
  letI := monoidAlgebraBaseChange K c
  mem_weightSpace.mpr (coact_monoidAlgebraBaseChange_tmul c a hv)

/-- **Weight submodules commute with scalar extension**: the `g`-weight submodule of the scalar
extension of a `k[G]`-comodule `V` is the scalar extension of the `g`-weight submodule of `V`. -/
theorem weightSpace_monoidAlgebraBaseChange {k K V : Type*} [CommRing k] [CommRing K] [Algebra k K]
    [AddCommGroup V] [Module k V] (c : Comodule k (MonoidAlgebra k G) V) (g : G) :
    letI := monoidAlgebraBaseChange K c
    weightSpace K G (K ⊗[k] V) g = (letI := c; weightSpace k G V g).baseChange K := by
  let := c
  let := baseChange (R := k) (H := MonoidAlgebra k G) (M := V) K
  let πK : K ⊗[k] MonoidAlgebra k G →ₗc[K] MonoidAlgebra K G :=
    (MonoidAlgebra.scalarTensorBialgEquiv k K (G := G)).toCoalgEquiv.toCoalgHom
  -- Corestriction along the identity does not change the weight submodules.
  have hid : DiagonalizableGroup.weightSpace V (CoalgHom.id k (MonoidAlgebra k G)) g =
      weightSpace k G V g := by
    ext v
    rw [DiagonalizableGroup.mem_weightSpace, mem_weightSpace,
      CoalgHom.toLinearMap_eq_ofClass, CoalgHom.id_toLinearMap, TensorProduct.map_id,
      LinearMap.id_apply]
  rw [← hid, ← DiagonalizableGroup.weightSpace_baseChange V _ πK (fun c ↦ ?_) g]
  · exact (DiagonalizableGroup.weightSpace_eq_comoduleWeightSpace (K ⊗[k] V) πK g).symm
  · exact (MonoidAlgebra.scalarTensorBialgEquiv_tmul k K 1 c).trans (one_smul K _)

end MonoidAlgebra

section BaseChange

variable {k : Type*} (K : Type*) {X V : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K]
  [AddCommMonoid X] [AddCommMonoid V] [Module k V]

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

/-- If `v` has weight `x`, then `a ⊗ v` has weight `x` in the scalar extension of the grading:
its coaction is `(a ⊗ v) ⊗ single x 1`. -/
theorem coact_addMonoidAlgebraBaseChange_tmul (c : Comodule k (AddMonoidAlgebra k X) V)
    (a : K) {x : X} {v : V} (hv : letI := c; v ∈ addWeightSpace k X V x) :
    letI := addMonoidAlgebraBaseChange K c
    coact (R := K) (C := AddMonoidAlgebra K X) (a ⊗ₜ[k] v) =
      (a ⊗ₜ[k] v) ⊗ₜ[K] AddMonoidAlgebra.single x (1 : K) := by
  let := c
  rw [mem_addWeightSpace] at hv
  simp [hv]

end BaseChange

section Ring

variable {k K X V : Type*} [CommRing k] [CommRing K] [Algebra k K] [AddCommMonoid X]
  [AddCommGroup V] [Module k V]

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
  refine ((isInternal_addWeightSpace K X (K ⊗[k] V)).submodule_iSupIndep.baseChange_eq_of_le
    (iSup_addWeightSpace_eq_top k X V) (fun x ↦ ?_) x).symm
  rw [Submodule.baseChange_le_iff_le_comap]
  intro v hv
  simpa only [Submodule.mem_comap, Submodule.restrictScalars_mem, TensorProduct.mk_apply,
    mem_addWeightSpace] using coact_addMonoidAlgebraBaseChange_tmul c (1 : K) hv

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

variable [Module.FaithfullyFlat k K]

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
  refine ⟨U, DirectSum.IsInternal.of_baseChange (S := K) ?_, hU⟩
  let := c
  simpa only [hU] using isInternal_addWeightSpace K X (K ⊗[k] V)

end Ring

end TauCeti.Comodule
