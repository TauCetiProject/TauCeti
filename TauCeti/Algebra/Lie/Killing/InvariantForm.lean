/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Killing
public import TauCeti.Algebra.Lie.InvariantForm.Pi
public import TauCeti.Algebra.Lie.Killing.Perfect
public import TauCeti.Algebra.Lie.Weights.Borel
-- Non-public: these appear only inside proofs, never in the type of an exported declaration.
import TauCeti.Algebra.Lie.Dual
import TauCeti.Algebra.Lie.Killing.Basic

/-!
# Invariant bilinear forms on a Killing Lie algebra

Let `L` be a Lie algebra over an algebraically closed field `K` whose adjoint module is
irreducible (for instance a simple Lie algebra) and whose Killing form is nondegenerate
(`LieAlgebra.IsKilling`); such an `L` is automatically finite-dimensional
(`TauCeti.finite_of_isKilling`). The Killing form is then a nonzero invariant form on the
irreducible module `L`, so by `TauCeti.LieModule.exists_eq_smul_of_lieInvariant` every invariant
bilinear form on `L` is a scalar multiple of it. In particular every invariant form on `L` is
symmetric, and the invariant symmetric forms `TauCeti.LieModule.invariantForms K L L` are the line
spanned by the Killing form.

In characteristic zero a finite-dimensional simple Lie algebra is Killing (Cartan's criterion,
`LieAlgebra.HasTrivialRadical.instIsKilling`), so this covers every finite-dimensional simple Lie
algebra over an algebraically closed field of characteristic zero.

An invariant form pairs the root spaces of `α` and `β` to zero unless `α + β = 0`
(`LinearMap.BilinForm.lieInvariant.apply_eq_zero_of_mem_genWeightSpace`). Over any field of
characteristic zero, for a splitting Cartan subalgebra of a Lie algebra with nondegenerate Killing
form, it follows that the positive nilradical of a base is orthogonal to the Borel subalgebra for
every invariant form, and that the Borel subalgebra is the whole orthogonal complement when the form
is nondegenerate.

## Main results

* `TauCeti.LieAlgebra.exists_eq_smul_killingForm`: **every invariant bilinear form on `L` is a
  scalar multiple of the Killing form.**
* `TauCeti.LieAlgebra.isSymm_of_lieInvariant`: every invariant bilinear form on `L` is symmetric.
* `TauCeti.LieAlgebra.invariantForms_eq_span_killingForm` and
  `TauCeti.LieAlgebra.finrank_invariantForms_eq_one`: the invariant symmetric forms on `L` are the
  line spanned by the Killing form.
* `TauCeti.LieAlgebra.finrank_invariantForms_pi_eq_card`: a finite product of such Lie algebras
  has one independent invariant symmetric form per factor.
* `LinearMap.BilinForm.lieInvariant.apply_eq_zero_of_mem_rootSpaceSpan`: an invariant form pairs
  the sums of the root spaces of `S` and `T` to zero if no root of `T` is the negative of a root of
  `S`.
* `LinearMap.BilinForm.lieInvariant.orthogonal_positiveNilradical_eq_borelSubalgebra`: **the
  orthogonal complement of the positive nilradical is the Borel subalgebra**, for every
  nondegenerate invariant form.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §5.1 for the
  Killing form and §6.1 for Schur's lemma.
-/

public section

open Module (finrank)

namespace TauCeti.LieAlgebra

open _root_.LieAlgebra TauCeti.LieModule

variable {K L : Type*} [Field K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
variable [_root_.LieModule.IsIrreducible K L L] [IsKilling K L]

/-- **Every invariant bilinear form on a Lie algebra is a multiple of the Killing form**, for a
Lie algebra over an algebraically closed field whose adjoint module is
irreducible and whose Killing form is nondegenerate, such as a simple Lie algebra in
characteristic zero. -/
theorem exists_eq_smul_killingForm {Φ : LinearMap.BilinForm K L} (hΦ : Φ.lieInvariant L) :
    ∃ c : K, Φ = c • killingForm K L :=
  have _i := _root_.LieModule.nontrivial_of_isIrreducible K L L
  have _f := finite_of_isKilling (R := K) (L := L)
  exists_eq_smul_of_lieInvariant hΦ (_root_.LieModule.traceForm_lieInvariant K L L)
    (IsKilling.killingForm_nondegenerate K L).ne_zero

/-- Every invariant bilinear form on a Lie algebra over an algebraically closed
field whose adjoint module is irreducible and whose Killing form is nondegenerate is symmetric. -/
theorem isSymm_of_lieInvariant {Φ : LinearMap.BilinForm K L} (hΦ : Φ.lieInvariant L) :
    Φ.IsSymm := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_killingForm hΦ
  exact (mem_invariantForms_iff.mp (traceForm_mem_invariantForms K L L)).2.smul c

variable (K L) in
/-- **The invariant symmetric bilinear forms on a Lie algebra over an
algebraically closed field whose adjoint module is irreducible and whose Killing form is
nondegenerate are the line spanned by the Killing form.** -/
theorem invariantForms_eq_span_killingForm : invariantForms K L L = K ∙ killingForm K L :=
  have _i := _root_.LieModule.nontrivial_of_isIrreducible K L L
  have _f := finite_of_isKilling (R := K) (L := L)
  invariantForms_eq_span_singleton (traceForm_mem_invariantForms K L L)
    (IsKilling.killingForm_nondegenerate K L).ne_zero

variable (K L) in
/-- The invariant symmetric bilinear forms on a Lie algebra over an
algebraically closed field whose adjoint module is irreducible and whose Killing form is
nondegenerate form a one-dimensional space. -/
theorem finrank_invariantForms_eq_one : finrank K (invariantForms K L L) = 1 := by
  have _i := _root_.LieModule.nontrivial_of_isIrreducible K L L
  have _f := finite_of_isKilling (R := K) (L := L)
  rw [invariantForms_eq_span_killingForm K L]
  exact finrank_span_singleton (V := LinearMap.BilinForm K L)
    (IsKilling.killingForm_nondegenerate K L).ne_zero

section Pi

variable {ι : Type*} [Fintype ι] (𝔤 : ι → Type*)
  [∀ i, LieRing (𝔤 i)] [∀ i, LieAlgebra K (𝔤 i)]
  [∀ i, _root_.LieModule.IsIrreducible K (𝔤 i) (𝔤 i)] [∀ i, IsKilling K (𝔤 i)]

/-- A finite product of simple Killing Lie algebras has one independent invariant symmetric
form per factor, over an algebraically closed field. -/
theorem finrank_invariantForms_pi_eq_card :
    finrank K (invariantForms K (∀ i, 𝔤 i) (∀ i, 𝔤 i)) = Fintype.card ι := by
  classical
  have _f (i : ι) := finite_of_isKilling (R := K) (L := 𝔤 i)
  rw [finrank_invariantForms_pi (fun i ↦ derivedSeries_one_eq_top_of_isKilling K (𝔤 i))]
  simp [finrank_invariantForms_eq_one]

end Pi

end TauCeti.LieAlgebra

/-! ### Root spaces and the Borel subalgebra -/

namespace LinearMap.BilinForm.lieInvariant

open LieAlgebra LieAlgebra.IsKilling TauCeti

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] {Φ : LinearMap.BilinForm K L}

/-- An invariant form pairs the Cartan subalgebra and the root spaces to zero. -/
theorem apply_eq_zero_of_mem_cartan_of_mem_rootSpaceSpan (hΦ : Φ.lieInvariant L)
    {S : Set H.root} {x y : L} (hx : x ∈ H) (hy : y ∈ rootSpaceSpan H S) : Φ x y = 0 := by
  have hx₀ : x ∈ rootSpace H (0 : H → K) := by
    rwa [rootSpace_zero_eq, LieSubalgebra.mem_toLieSubmodule]
  rw [rootSpaceSpan_eq_iSup] at hy
  refine LieSubmodule.iSup_induction _ (motive := fun y ↦ Φ x y = 0) hy (fun β y hy ↦ ?_)
    (by simp) fun y y' h h' ↦ by simp [h, h']
  refine apply_eq_zero_of_mem_genWeightSpace (L := H) (χ := 0) (fun t ↦ hΦ t) (fun h0 ↦ ?_)
    hx₀ hy
  rw [zero_add] at h0
  exact (Finset.mem_filter.1 (β : H.root).property).2 h0

/-- An invariant form pairs the root spaces and the Cartan subalgebra to zero. -/
theorem apply_eq_zero_of_mem_rootSpaceSpan_of_mem_cartan (hΦ : Φ.lieInvariant L)
    {S : Set H.root} {x y : L} (hx : x ∈ rootSpaceSpan H S) (hy : y ∈ H) : Φ x y = 0 :=
  (LinearMap.BilinForm.lieInvariant_flip hΦ).apply_eq_zero_of_mem_cartan_of_mem_rootSpaceSpan hy hx

variable [IsKilling K L] [LieModule.IsTriangularizable K H L]

/-- If no root in `T` is the negative of a root in `S`, then an invariant form pairs the sums of the
root spaces of `S` and of `T` to zero. -/
theorem apply_eq_zero_of_mem_rootSpaceSpan (hΦ : Φ.lieInvariant L) {S T : Set H.root}
    (h : ∀ α ∈ S, -α ∉ T) {x y : L} (hx : x ∈ rootSpaceSpan H S) (hy : y ∈ rootSpaceSpan H T) :
    Φ x y = 0 := by
  rw [rootSpaceSpan_eq_iSup] at hx hy
  refine LieSubmodule.iSup_induction _ (motive := fun x ↦ Φ x y = 0) hx (fun α x hx ↦ ?_)
    (by simp) fun x x' h h' ↦ by simp [h, h']
  refine LieSubmodule.iSup_induction _ (motive := fun y ↦ Φ x y = 0) hy (fun β y hy ↦ ?_)
    (by simp) fun y y' h h' ↦ by simp [h, h']
  refine apply_eq_zero_of_mem_genWeightSpace (L := H) (fun t ↦ hΦ t) (fun h0 ↦ h α α.property ?_)
    hx hy
  convert β.property
  refine Subtype.ext ?_
  rw [IsKilling.val_neg_root]
  exact LieModule.Weight.ext fun z ↦ by
    simpa using (eq_neg_of_add_eq_zero_right (congrFun h0 z)).symm

variable (b : (rootSystem H).Base)

/-- An invariant form pairs the positive nilradical and the Borel subalgebra to zero. -/
theorem apply_eq_zero_of_mem_positiveNilradical_of_mem_borelSubalgebra (hΦ : Φ.lieInvariant L)
    {x y : L} (hx : x ∈ positiveNilradical H b) (hy : y ∈ borelSubalgebra H b) : Φ x y = 0 := by
  rw [← LieSubalgebra.mem_toSubmodule, borelSubalgebra_toSubmodule, Submodule.mem_sup] at hy
  obtain ⟨u, hu, n, hn, rfl⟩ := hy
  rw [LieSubalgebra.mem_toSubmodule, mem_positiveNilradical] at hn
  rw [mem_positiveNilradical] at hx
  rw [map_add, hΦ.apply_eq_zero_of_mem_rootSpaceSpan_of_mem_cartan hx hu,
    hΦ.apply_eq_zero_of_mem_rootSpaceSpan (fun α hα hα' ↦ ?_) hx hn, add_zero]
  rw [← IsKilling.rootSystem_reflectionPerm_self_eq_neg] at hα'
  exact reflectionPerm_self_notMem_posRoots _ b hα hα'

/-- **The orthogonal complement of the positive nilradical is the Borel subalgebra**, for every
nondegenerate invariant form. -/
theorem orthogonal_positiveNilradical_eq_borelSubalgebra (hΦ : Φ.lieInvariant L)
    (hnd : Φ.SeparatingRight) :
    Φ.orthogonal (positiveNilradical H b).toSubmodule = (borelSubalgebra H b).toSubmodule := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx y hy ↦
    hΦ.apply_eq_zero_of_mem_positiveNilradical_of_mem_borelSubalgebra b hy hx
  -- The component `g` of `x` in the negative nilradical is orthogonal to the whole of `L`.
  obtain ⟨g, hg, y, hy, rfl⟩ := exists_mem_negativeNilradical_add_mem_borelSubalgebra H b x
  suffices g = 0 by simpa [this] using hy
  refine hnd g fun z ↦ ?_
  obtain ⟨m, hm, u, hu, rfl⟩ := exists_mem_negativeNilradical_add_mem_borelSubalgebra H b z
  rw [← LieSubalgebra.mem_toSubmodule, borelSubalgebra_toSubmodule, Submodule.mem_sup] at hu
  obtain ⟨u, hu, n, hn, rfl⟩ := hu
  have hng : Φ n g = 0 := by
    have h := LinearMap.BilinForm.mem_orthogonal_iff.1 hx n hn
    rwa [map_add, hΦ.apply_eq_zero_of_mem_positiveNilradical_of_mem_borelSubalgebra b hn hy,
      add_zero] at h
  rw [mem_negativeNilradical] at hg hm
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hng,
    hΦ.apply_eq_zero_of_mem_cartan_of_mem_rootSpaceSpan hu hg,
    hΦ.apply_eq_zero_of_mem_rootSpaceSpan (fun α hα hα' ↦ ?_) hm hg, add_zero, add_zero]
  rw [← IsKilling.rootSystem_reflectionPerm_self_eq_neg] at hα'
  exact reflectionPerm_self_notMem_negRoots _ b hα hα'

end LinearMap.BilinForm.lieInvariant
