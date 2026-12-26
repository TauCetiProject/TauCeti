/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import Mathlib.Data.Int.Interval
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Bounds
import TauCeti.Algebra.AlgebraicGroup.Representation.ExteriorPower
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct
import TauCeti.LinearAlgebra.ExteriorAlgebra.Subspace
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Cocharacters with the same weight multiplicities

Let `G = Spec H` be a reduced affine group of finite type over an algebraically closed field `k`,
and let `l` and `l'` be cocharacters of `G` with the same weight multiplicities on every
finite-dimensional representation. Then on each finite-dimensional representation `V` a single
rational point `g` of `G` carries the weight filtration of `V` for `l'` onto the one for `l`
(`BialgHom.exists_map_weightFiltration_eq`).

A step of the filtration for `l` is encoded by a top weight vector in an exterior power of `V`
(`Module.Basis.isTopWeightVector_exteriorPower`), and the finitely many different steps together by
a top weight vector `v` in a tensor product `E` of such exterior powers. In the same way `l'` gives
a top weight vector `v'` in `E`, of the same weight. The two lines are conjugate under `G(k)`
(`TauCeti.Comodule.exists_span_basePointsRepresentation_eq_of_isTopWeightVector`), and a point
carrying the line of `v'` to that of `v` carries each step for `l'` to the step for `l`.

Conversely, conjugate cocharacters have the same weight multiplicities
(`BialgHom.finrank_cocharacterWeightSpace_conjCocharacter`).

## References

* J. S. Milne, *Algebraic Groups* (2017), §4.h, for the encoding of a subspace by a line in an
  exterior power.
-/

public section

open TauCeti Module TauCeti.Comodule
open scoped TensorProduct

namespace BialgHom

universe u

variable {k H V : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup V] [Module k V] [Comodule k H V] {l l' : H →ₐc[k] LaurentPolynomial k}

attribute [local instance] Comodule.exteriorPower Comodule.tensor

/-- For the filtration step at `a`, an exterior power of `V` contains top weight vectors `v` for `l`
and `v'` for `l'` of the same weight, such that a rational point carrying the line of `v'` to that
of `v` carries the step for `l'` to the step for `l`. -/
private theorem exists_isTopWeightVector_step [Module.Finite k V]
    (h : ∀ n, finrank k (l.cocharacterWeightSpace V n) = finrank k (l'.cocharacterWeightSpace V n))
    (a : ℤ) :
    ∃ (d : ℕ) (n : ℤ) (v v' : ⋀[k]^d V), l.IsTopWeightVector n v ∧ l'.IsTopWeightVector n v' ∧
      ∀ g : WithConv (H →ₐ[k] k), k ∙ basePointsRepresentation (⋀[k]^d V) g v' = k ∙ v →
        (l'.weightFiltration V a).map (basePointsRepresentation V g) = l.weightFiltration V a := by
  classical
  obtain ⟨ι, _, b, b', wt, hb, hb'⟩ := exists_basis_basis_mem_cocharacterWeightSpace h
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let s : Set.powersetCard ι (Finset.univ.filter fun i ↦ a ≤ wt i).card := ⟨_, rfl⟩
  have hs (i : ι) : i ∈ s.val ↔ a ≤ wt i := by simp [s]
  refine ⟨_, _, _, _, b.isTopWeightVector_exteriorPower l hb hs,
    b'.isTopWeightVector_exteriorPower l' hb' hs, fun g hg ↦ ?_⟩
  -- Compare `g` with the linear automorphism taking `b` to `b'`.
  let e : V ≃ₗ[k] V := b.equiv b' (Equiv.refl ι)
  let f : V ≃ₗ[k] V := e.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv k V
    (Representation.asGroupHom (basePointsRepresentation V) g))
  have hf : f.toLinearMap = basePointsRepresentation V g ∘ₗ e.toLinearMap := by
    ext x
    simp [f, Representation.asGroupHom_apply]
  have hbb : exteriorPower.map _ e.toLinearMap (b.exteriorPower _ s) = b'.exteriorPower _ s := by
    simp [e, exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family, Function.comp_def]
  have hline := (b.map_span_exteriorPower_eq_iff s f).mp (by
    rw [Submodule.map_span, Set.image_singleton, hf, _root_.exteriorPower.map_comp,
      LinearMap.comp_apply, hbb, ← basePointsRepresentation_exteriorPower]
    exact hg)
  have hsv : (s.val : Set ι) = {i | a ≤ wt i} := by ext i; simp [s]
  rw [b.weightFiltration_eq_span l hb, b'.weightFiltration_eq_span l' hb', ← hsv]
  rw [hf, Submodule.map_comp, Submodule.map_span _ (b '' _), ← Set.image_comp] at hline
  simpa [e, Function.comp_def] using hline

/-- For finitely many filtration steps, some representation contains top weight vectors `v` for `l`
and `v'` for `l'` of the same weight, such that a rational point carrying the line of `v'` to that
of `v` carries each of these steps for `l'` to the one for `l`. -/
private theorem exists_isTopWeightVector_finset [Module.Finite k V]
    (h : ∀ n, finrank k (l.cocharacterWeightSpace V n) = finrank k (l'.cocharacterWeightSpace V n))
    (s : Finset ℤ) :
    ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module k E) (_ : Module.Finite k E)
      (_ : Comodule k H E) (n : ℤ) (v v' : E), l.IsTopWeightVector n v ∧
      l'.IsTopWeightVector n v' ∧
      ∀ g : WithConv (H →ₐ[k] k), k ∙ basePointsRepresentation E g v' = k ∙ v → ∀ a ∈ s,
        (l'.weightFiltration V a).map (basePointsRepresentation V g) = l.weightFiltration V a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let _ : Comodule k H k := Comodule.trivial
    exact ⟨k, inferInstance, inferInstance, inferInstance, inferInstance, 0, 1, 1,
      l.isTopWeightVector_trivial_one, l'.isTopWeightVector_trivial_one, by simp⟩
  | insert a s _ ih =>
    obtain ⟨E, _, _, _, _, m, v, v', hv, hv', hE⟩ := ih
    obtain ⟨d, n, w, w', hw, hw', hstep⟩ := exists_isTopWeightVector_step h a
    refine ⟨E ⊗[k] ⋀[k]^d V, inferInstance, inferInstance, inferInstance, inferInstance, m + n,
      v ⊗ₜ w, v' ⊗ₜ w', hv.tmul hw ?_, hv'.tmul hw' ?_, fun g hg ↦ ?_⟩
    · exact tmul_ne_zero hv.ne_zero hw.ne_zero
    · exact tmul_ne_zero hv'.ne_zero hw'.ne_zero
    rw [basePointsRepresentation_tensor_tmul,
      span_singleton_tmul_eq_iff hv.ne_zero hw.ne_zero] at hg
    exact Finset.forall_mem_insert _ _ _ |>.mpr ⟨hstep g hg.2, hE g hg.1⟩

variable (V) in
/-- **Equal weight multiplicities give conjugate weight filtrations.** Let `l` and `l'` be
cocharacters of a reduced group `G` of finite type over an algebraically closed field, with the same
weight multiplicities on every finite-dimensional representation. On each such representation `V`, a
rational point of `G` carries the weight filtration for `l'` onto the one for `l`. -/
theorem exists_map_weightFiltration_eq [IsAlgClosed k] [Algebra.FiniteType k H] [IsReduced H]
    [Module.Finite k V]
    (h : ∀ (M : Type u) [AddCommGroup M] [Module k M] [Module.Finite k M] [Comodule k H M] (n : ℤ),
      finrank k (l.cocharacterWeightSpace M n) = finrank k (l'.cocharacterWeightSpace M n)) :
    ∃ g : WithConv (H →ₐ[k] k), ∀ a,
      (l'.weightFiltration V a).map (basePointsRepresentation V g) = l.weightFiltration V a := by
  obtain ⟨p, hp⟩ := ((l.eventually_weightFiltration_eq_top V).and
    (l'.eventually_weightFiltration_eq_top V)).exists_forall_of_atBot
  obtain ⟨q, hq⟩ := ((l.eventually_weightFiltration_eq_bot V).and
    (l'.eventually_weightFiltration_eq_bot V)).exists_forall_of_atTop
  obtain ⟨E, _, _, _, _, n, v, v', hv, hv', hE⟩ :=
    exists_isTopWeightVector_finset (h V) (Finset.Icc p q)
  obtain ⟨g, hg⟩ := exists_span_basePointsRepresentation_eq_of_isTopWeightVector hv hv'
    fun N ↦ h N n
  refine ⟨g, fun a ↦ ?_⟩
  rcases lt_or_ge a p with ha | ha
  · rw [(hp a ha.le).1, (hp a ha.le).2, Submodule.map_top, LinearMap.range_eq_top]
    exact (Representation.apply_bijective (basePointsRepresentation V) g).surjective
  · rcases lt_or_ge q a with ha' | ha'
    · rw [(hq a ha'.le).1, (hq a ha'.le).2, Submodule.map_bot]
    · exact hE g hg a (Finset.mem_Icc.mpr ⟨ha, ha'⟩)

end BialgHom
