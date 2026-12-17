/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Two.Stabilizer
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Representation
import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Commutant

/-!
# The symmetric square of the Leech lattice restricted to `Co₂`

Let `Λ` be the Leech lattice, with form `B` on `ℚ²⁴`, let `Co₀` be its isometry group and
`Co₁ = Co₀ / {±1}`. The group `Co₁` acts by conjugation on the endomorphisms of `ℚ²⁴` that are
self-adjoint for `B`, a space of dimension `300` identified by `A ↦ B(A ·, ·)` with the
symmetric square of `ℚ²⁴`
(`TauCeti.IntegralLattice.Isometry.selfAdjointRepresentation leechLattice`). This is the
representation `300_x` of Höhn and Seysen, on which their group `G_x0` acts through its quotient
`Co₁`. This file restricts it to the permutation model
`TauCeti.Sporadic.Co2` of the second Conway group, identified with the stabilizer in `Co₁` of
the class of the minimal vector `v = (2, 2, 0, …, 0)` by `Co1.stabilizerFixedClassEquiv`, and
decomposes the restriction into irreducible constituents of dimensions `1`, `1`, `23` and `275`.
This is the part of Lemma 2.1 of Höhn and Seysen about `300_x`.

The model acts on `ℚ²⁴` through the homomorphism `Co2.leechIsometryHom` to `Co₀`, whose range is
the stabilizer of `v` in `Co₀`: this is the representation `Co2.leechRepresentation`, of
dimension `24`. It preserves `B` and fixes `v`, and the restriction of `300_x` to the model is
the conjugation action attached to it
(`Co2.selfAdjointRepresentation_comp_stabilizerFixedClassEquiv_symm`). The general decomposition
`TauCeti.Representation.IsInvariantForm.prodEquivSelfAdjointRepresentation` at the fixed vector
`v` therefore applies:

```text
(a, b, w, T) ↦ a + b B(v, ·) v + (B(v, ·) w + B(w, ·) v) + T
```

is an equivalence of representations of the model from the direct sum of two trivial
representations on `ℚ`, of the representation on the orthogonal complement `v^⊥` and of the
representation on the traceless self-adjoint endomorphisms annihilating `v` onto the restriction
of `300_x`. The last two constituents are irreducible, because the subspaces of `ℚ²⁴` and of the
endomorphisms that are stable under the stabilizer of `v` in `Co₀` are known
(`TauCeti.Sporadic.Co0.eq_bot_or_eq_span_singleton_or_eq_orthogonal_or_eq_top_of_forall_apply_mem`
and `TauCeti.Sporadic.Co0.eq_bot_or_eq_tracelessSelfAdjointSubmodule_of_forall_conj_mem`).
The vectors of `300_x` fixed by the model are the endomorphisms `a + b B(·, v) v`.

## Main declarations

* `TauCeti.Sporadic.Co2.leechRepresentation`: the representation of the model on `ℚ²⁴`.
* `TauCeti.Sporadic.Co2.selfAdjointRepresentation_comp_stabilizerFixedClassEquiv_symm`: the
  restriction of the representation `300_x` of `Co₁` to the model is the conjugation action of
  the model on the self-adjoint endomorphisms.
* `TauCeti.Sporadic.Co2.prodEquivSelfAdjointRepresentation`: the decomposition of this
  restriction into two trivial representations and the representations on `v^⊥` and on the
  traceless self-adjoint endomorphisms annihilating `v`.
* `TauCeti.Sporadic.Co2.coe_prodEquivSelfAdjointRepresentation_apply`: the formula for this
  decomposition.
* `TauCeti.Sporadic.Co2.isIrreducible_orthogonalRepresentation`,
  `TauCeti.Sporadic.Co2.finrank_orthogonal_span_singleton_fixedVector`: the representation on
  `v^⊥` is irreducible of dimension `23`.
* `TauCeti.Sporadic.Co2.isIrreducible_tracelessSelfAdjointRepresentation`,
  `TauCeti.Sporadic.Co2.finrank_tracelessSelfAdjointSubmodule_fixedVector`: the representation
  on the traceless self-adjoint endomorphisms annihilating `v` is irreducible of dimension
  `275`.
* `TauCeti.Sporadic.Co2.mem_invariants_selfAdjointRepresentation_iff`: the vectors of `300_x`
  fixed by the model are the endomorphisms `a + b B(·, v) v`.

## References

* G. Höhn and M. Seysen, *The Monster group and Majorana involutions*, arXiv:2508.01037,
  Lemma 2.1.
* J. H. Conway, *A group of order 8,315,553,613,086,720,000*, Bull. London Math. Soc. **1**
  (1969), 79–88.
-/

public section

namespace TauCeti.Sporadic.Co2

open IntegralLattice MulAction TauCeti.Representation

/-- The minimal vector `(2, 2, 0, …, 0)` has inner product `4` with itself. -/
private theorem form_fixedVector_fixedVector :
    leechLattice.form (fixedVector : Fin 24 → ℚ) fixedVector = 4 :=
  (leechLattice.norm_apply _).symm.trans (mem_vectorsOfNorm.mp fixedVector_mem_vectorsOfNorm)

/-- The minimal vector `(2, 2, 0, …, 0)` is not zero. -/
private theorem fixedVector_ne_zero : (fixedVector : Fin 24 → ℚ) ≠ 0 := fun h ↦ by
  simpa [h] using form_fixedVector_fixedVector

/-! ### The representation of the model on the ambient space of the Leech lattice -/

/-- **The representation of the model of `Co₂` on the ambient space of the Leech lattice**: an
element of the model acts on `ℚ²⁴` by its isometry `Co2.leechIsometryHom` of the Leech
lattice. -/
noncomputable def leechRepresentation : Representation ℚ Co2 (Fin 24 → ℚ) :=
  (Isometry.representation leechLattice).comp leechIsometryHom

/-- An element of the model acts on `ℚ²⁴` by its isometry of the Leech lattice. -/
@[simp]
theorem leechRepresentation_apply (h : Co2) (x : Fin 24 → ℚ) :
    leechRepresentation h x = leechIsometryHom h x :=
  Isometry.representation_apply _ x

/-- The form of the Leech lattice is invariant for the representation of the model on `ℚ²⁴`. -/
theorem isInvariantForm_leechRepresentation :
    IsInvariantForm leechRepresentation leechLattice.form :=
  (Isometry.isInvariantForm_representation leechLattice).comp leechIsometryHom

/-- The model fixes the minimal vector `(2, 2, 0, …, 0)`. -/
theorem fixedVector_mem_invariants_leechRepresentation :
    (fixedVector : Fin 24 → ℚ) ∈ leechRepresentation.invariants :=
  fun h ↦ by rw [leechRepresentation_apply, leechIsometryHom_apply_fixedVector]

/-- The conjugation action of the model on the endomorphisms of `ℚ²⁴` is conjugation by the
ambient linear equivalence of the isometry of an element. -/
theorem linHom_leechRepresentation_apply (h : Co2) (A : Module.End ℚ (Fin 24 → ℚ)) :
    leechRepresentation.linHom leechRepresentation h A =
      (leechIsometryHom h : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ)).conj A := by
  rw [← Isometry.linHom_representation_apply]
  simp [leechRepresentation, Representation.linHom_apply]

/-! ### The restriction of the symmetric square -/

/-- **The restriction of `300_x` to the model of `Co₂`.** The representation of `Co₁` on the
self-adjoint endomorphisms of `ℚ²⁴`, restricted to the model `Co2` along the isomorphism
`Co1.stabilizerFixedClassEquiv` of the model with the stabilizer of the class of
`(2, 2, 0, …, 0)`, is the conjugation action of the model on the self-adjoint endomorphisms
through its representation on `ℚ²⁴`. -/
theorem selfAdjointRepresentation_comp_stabilizerFixedClassEquiv_symm :
    (Isometry.selfAdjointRepresentation leechLattice).comp
        ((stabilizer Co1 fixedClass).subtype.comp
          Co1.stabilizerFixedClassEquiv.symm.toMonoidHom) =
      isInvariantForm_leechRepresentation.selfAdjointRepresentation := by
  refine MonoidHom.ext fun h ↦ LinearMap.ext fun A ↦ Subtype.ext ?_
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Subgroup.subtype_apply, ← mk_leechIsometryHom,
    Isometry.coe_selfAdjointRepresentation_mk_apply,
    IsInvariantForm.coe_selfAdjointRepresentation_apply, linHom_leechRepresentation_apply]

/-- **The decomposition of the restriction of `300_x` to the model of `Co₂`.** The map

```text
(a, b, w, T) ↦ a + b B(v, ·) v + (B(v, ·) w + B(w, ·) v) + T,
```

for the form `B` of the Leech lattice and its minimal vector `v = (2, 2, 0, …, 0)`, is an
equivalence of representations of the model `Co2` from the direct sum of two copies of the
trivial representation on `ℚ`, of the representation on the orthogonal complement of `v` and of
the representation on the traceless self-adjoint endomorphisms annihilating `v` onto the
conjugation action on the self-adjoint endomorphisms of `ℚ²⁴`, the restriction of `300_x`
(`Co2.selfAdjointRepresentation_comp_stabilizerFixedClassEquiv_symm`). -/
noncomputable def prodEquivSelfAdjointRepresentation :
    ((Representation.trivial ℚ Co2 ℚ).prod ((Representation.trivial ℚ Co2 ℚ).prod
      ((isInvariantForm_leechRepresentation.orthogonalRepresentation
          fixedVector_mem_invariants_leechRepresentation).prod
        (isInvariantForm_leechRepresentation.tracelessSelfAdjointRepresentation
          fixedVector_mem_invariants_leechRepresentation)))).Equiv
      isInvariantForm_leechRepresentation.selfAdjointRepresentation :=
  isInvariantForm_leechRepresentation.prodEquivSelfAdjointRepresentation
    fixedVector_mem_invariants_leechRepresentation leechLattice.isSymm
    (form_fixedVector_fixedVector.trans_ne (by norm_num)) (by simp)

/-- The decomposition of the restriction of `300_x` to the model of `Co₂` maps `(a, b, w, T)` to
the endomorphism `a + b B(v, ·) v + (B(v, ·) w + B(w, ·) v) + T`, for the form `B` of the Leech
lattice and its minimal vector `v = (2, 2, 0, …, 0)`. -/
@[simp]
theorem coe_prodEquivSelfAdjointRepresentation_apply
    (p : ℚ × ℚ × leechLattice.form.orthogonal (ℚ ∙ (fixedVector : Fin 24 → ℚ)) ×
      leechLattice.form.tracelessSelfAdjointSubmodule (fixedVector : Fin 24 → ℚ)) :
    (prodEquivSelfAdjointRepresentation p : Module.End ℚ (Fin 24 → ℚ)) =
      p.1 • (1 : Module.End ℚ (Fin 24 → ℚ)) +
        p.2.1 • (leechLattice.form (fixedVector : Fin 24 → ℚ)).smulRight
          (fixedVector : Fin 24 → ℚ) +
          ((leechLattice.form (fixedVector : Fin 24 → ℚ)).smulRight (p.2.2.1 : Fin 24 → ℚ) +
            (leechLattice.form (p.2.2.1 : Fin 24 → ℚ)).smulRight (fixedVector : Fin 24 → ℚ)) +
        p.2.2.2 := by
  rw [prodEquivSelfAdjointRepresentation, ← Representation.Equiv.coe_toIntertwiningMap,
    ← Representation.Equiv.toLinearEquiv_apply,
    IsInvariantForm.toLinearEquiv_prodEquivSelfAdjointRepresentation,
    LinearMap.BilinForm.coe_prodEquivSelfAdjointSubmodule_apply]

/-! ### The irreducible constituents -/

/-- The orthogonal complement of the minimal vector `(2, 2, 0, …, 0)` in the ambient space of
the Leech lattice has dimension `23`. -/
theorem finrank_orthogonal_span_singleton_fixedVector :
    Module.finrank ℚ (leechLattice.form.orthogonal (ℚ ∙ (fixedVector : Fin 24 → ℚ))) = 23 :=
  Co0.finrank_orthogonal_span_singleton fixedVector_ne_zero

/-- **The constituent of dimension `23` is irreducible.** The representation of the model of
`Co₂` on the orthogonal complement of the minimal vector `(2, 2, 0, …, 0)` in the ambient space
of the Leech lattice is irreducible. -/
theorem isIrreducible_orthogonalRepresentation :
    (isInvariantForm_leechRepresentation.orthogonalRepresentation
      fixedVector_mem_invariants_leechRepresentation).IsIrreducible := by
  refine IsInvariantForm.isIrreducible_orthogonalRepresentation _ _ (fun h ↦ ?_) fun U hU hg ↦ ?_
  · have h23 := finrank_orthogonal_span_singleton_fixedVector
    rw [h, finrank_bot] at h23
    omega
  · -- The complement does not contain `v`, which excludes the line `ℚ v` and the whole space.
    have hv : (fixedVector : Fin 24 → ℚ) ∉ U := fun hvU ↦ by
      have h := LinearMap.BilinForm.mem_orthogonal_iff.mp (hU hvU) _
        (Submodule.mem_span_singleton_self _)
      rw [form_fixedVector_fixedVector] at h
      norm_num at h
    have hU' : ∀ g : Co0, g (fixedVector : Fin 24 → ℚ) = fixedVector → ∀ x ∈ U, g x ∈ U :=
      forall_leechIsometryHom_iff.mp fun h x hx ↦ by
        simpa only [leechRepresentation_apply] using hg h x hx
    rcases Co0.eq_bot_or_eq_span_singleton_or_eq_orthogonal_or_eq_top_of_forall_apply_mem
      fixedVector_mem_vectorsOfNorm hU' with h | h | h | h
    · exact Or.inl h
    · exact absurd (h ▸ Submodule.mem_span_singleton_self _) hv
    · exact Or.inr h
    · exact absurd (h ▸ Submodule.mem_top) hv

/-- The traceless self-adjoint endomorphisms of the ambient space of the Leech lattice
annihilating the minimal vector `(2, 2, 0, …, 0)` make up a space of dimension `275`. -/
theorem finrank_tracelessSelfAdjointSubmodule_fixedVector :
    Module.finrank ℚ
      (leechLattice.form.tracelessSelfAdjointSubmodule (fixedVector : Fin 24 → ℚ)) = 275 :=
  Co0.finrank_tracelessSelfAdjointSubmodule fixedVector_ne_zero

/-- **The constituent of dimension `275` is irreducible.** The representation of the model of
`Co₂` by conjugation on the traceless self-adjoint endomorphisms of the ambient space of the
Leech lattice annihilating the minimal vector `(2, 2, 0, …, 0)` is irreducible. -/
theorem isIrreducible_tracelessSelfAdjointRepresentation :
    Representation.IsIrreducible
      (V := leechLattice.form.tracelessSelfAdjointSubmodule (fixedVector : Fin 24 → ℚ))
      (isInvariantForm_leechRepresentation.tracelessSelfAdjointRepresentation
        fixedVector_mem_invariants_leechRepresentation) :=
  IsInvariantForm.isIrreducible_tracelessSelfAdjointRepresentation _ _
    (Co0.tracelessSelfAdjointSubmodule_ne_bot fixedVector_mem_vectorsOfNorm) fun U hU hg ↦
    Co0.eq_bot_or_eq_tracelessSelfAdjointSubmodule_of_forall_conj_mem
      fixedVector_mem_vectorsOfNorm hU <| forall_leechIsometryHom_iff.mp fun h A hA ↦ by
        simpa only [linHom_leechRepresentation_apply] using hg h A hA

/-! ### The fixed vectors -/

/-- **The vectors of `300_x` fixed by the model of `Co₂`.** A self-adjoint endomorphism `A` of
the ambient space of the Leech lattice is fixed by the conjugation action of the model exactly
when it is `a + b B(·, v) v` for some rational numbers `a` and `b`, where `B` is the form of the
Leech lattice and `v = (2, 2, 0, …, 0)`. -/
theorem mem_invariants_selfAdjointRepresentation_iff
    {A : leechLattice.form.selfAdjointSubmodule} :
    A ∈ isInvariantForm_leechRepresentation.selfAdjointRepresentation.invariants ↔
      ∃ a b : ℚ, ∀ x, (A : Module.End ℚ (Fin 24 → ℚ)) x =
        a • x + (b * leechLattice.form x fixedVector) • (fixedVector : Fin 24 → ℚ) := by
  rw [IsInvariantForm.mem_invariants_selfAdjointRepresentation_iff,
    ← Co0.forall_apply_comm_iff_of_mem_vectorsOfNorm_four fixedVector_mem_vectorsOfNorm,
    ← forall_leechIsometryHom_iff]
  simp only [leechRepresentation_apply]

end TauCeti.Sporadic.Co2
