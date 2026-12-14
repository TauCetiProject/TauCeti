/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Jacobi.ContactLine
public import TauCeti.Geometry.Manifold.Distribution.Diffeomorph
public import TauCeti.Geometry.Manifold.Distribution.Preserving.Diffeomorph
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# The Jacobi Lie algebra under contactomorphisms

Let `ξ` and `ξ'` be smooth contact structures on nonempty Hausdorff manifolds `M` and `N`, and let
`h : M → N` be a contactomorphism: a smooth diffeomorphism whose differential carries `ξ` onto
`ξ'`, so that `v ∈ ξ_x` exactly when `dh_x v ∈ ξ'_(h x)`. No contact form or coorientation is
chosen. The Jacobi Lie algebra of `ξ` (`TauCeti.IsContactDistribution.JacobiLieAlgebra`) consists
of the smooth sections of the contact line `TM ⧸ ξ`, with the bracket transported from the
contact vector fields. This file shows that `h` induces an isomorphism of Lie algebras

`h^* : JacobiLieAlgebra ξ' ≃ JacobiLieAlgebra ξ`

(`Diffeomorph.jacobiLieAlgebraPullbackLieEquiv`): a section `s` of `TN ⧸ ξ'` goes to the section
of `TM ⧸ ξ` represented by the pullback `h^* X_s` of its contact vector field `X_s`, which is again
a contact vector field (`Diffeomorph.preservesDistributionLieEquiv`).

* **The class of a vector field.** For every smooth vector field `V` on `N`, `h^* [V] = [h^* V]`
  (`Diffeomorph.jacobiLieAlgebraPullbackLieEquiv_mkQ`): the pullback of contact vector fields
  respects congruence modulo the contact structures.
* **Pointwise description.** The differential `dh_x` induces an isomorphism
  `T_x M ⧸ ξ_x ≃ T_(h x) N ⧸ ξ'_(h x)` of the fibres of the contact lines
  (`IsLocalDiffeomorphAt.mfderivQuotientEquiv`), and it sends `(h^* s) x` to `s (h x)`
  (`Diffeomorph.mfderivQuotientEquiv_jacobiLieAlgebraPullbackLieEquiv_apply`). So `h^*` is the
  pullback of sections of the contact line along the bundle isomorphism induced by `dh`.
* **Functoriality.** The identity induces the identity, a composite induces the composite in the
  opposite order, and `h⁻¹` induces the inverse
  (`Diffeomorph.jacobiLieAlgebraPullbackLieEquiv_refl`,
  `Diffeomorph.jacobiLieAlgebraPullbackLieEquiv_trans`,
  `Diffeomorph.jacobiLieAlgebraPullbackLieEquiv_symm`).
* **Contact forms.** If `ξ = ker α`, `ξ' = ker α'` and `h^* α' = g α`, then reading sections of the
  contact lines as contact Hamiltonians through `α` and `α'`
  (`TauCeti.IsContactDistribution.jacobiLieAlgebraLieEquiv`), the pullback of the section with
  Hamiltonian `H'` has Hamiltonian `(H' ∘ h) / g`
  (the `Diffeomorph` lemma
  `mul_jacobiLieAlgebraEquiv_jacobiLieAlgebraLieEquiv_jacobiLieAlgebraPullbackLieEquiv_apply`).
  This is the transformation law `h^* X_(H') = X_((H' ∘ h) / g)` of contact Hamiltonian vector
  fields under contactomorphisms, which the line-valued formulation makes independent of the forms.

## Main definitions

* `Diffeomorph.jacobiLieAlgebraPullbackLieEquiv`: the isomorphism of Jacobi Lie algebras induced
  by a contactomorphism.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008,
  Section 2.3 (contact vector fields and contact Hamiltonians).
* S. Courte, S. Guillermou, *Introduction to contact geometry*, Remark 3.8 (contact vector fields
  as sections of the contact line).
-/

public section

noncomputable section

open Set VectorField TauCeti
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [Nonempty M] [T2Space M] {D : Π x : M, Submodule ℝ (TangentSpace I x)}
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [Nonempty N] [T2Space N] {D' : Π y : N, Submodule ℝ (TangentSpace J y)}

namespace Diffeomorph

variable (h : M ≃ₘ⟮I, J⟯ N) (hD : IsContactDistribution I ∞ D)
  (hD' : IsContactDistribution J ∞ D') (hDD' : ∀ x v, v ∈ D x ↔ mfderiv I J h x v ∈ D' (h x))

/-- **The isomorphism of Jacobi Lie algebras induced by a contactomorphism.** A diffeomorphism
`h : M → N` whose differential carries the contact structure `ξ` onto `ξ'` pulls a section `s` of
the contact line `TN ⧸ ξ'` back to the section `[h^* X_s]` of `TM ⧸ ξ`, where `X_s` is the contact
vector field of `s`. Pointwise, `(h^* s) x` corresponds to `s (h x)` under the isomorphism of
fibres induced by `dh_x`
(`Diffeomorph.mfderivQuotientEquiv_jacobiLieAlgebraPullbackLieEquiv_apply`). -/
def jacobiLieAlgebraPullbackLieEquiv : hD'.JacobiLieAlgebra ≃ₗ⁅ℝ⁆ hD.JacobiLieAlgebra :=
  (hD'.contactVectorFieldLieEquiv.trans (h.preservesDistributionLieEquiv hDD')).trans
    hD.contactVectorFieldLieEquiv.symm

/-- The contact vector field of the pullback of a section `s` of the contact line of `ξ'` is the
pullback `h^* X_s` of the contact vector field `X_s` of `s`. -/
@[simp]
theorem contactVectorFieldLieEquiv_jacobiLieAlgebraPullbackLieEquiv (s : hD'.JacobiLieAlgebra) :
    hD.contactVectorFieldLieEquiv (h.jacobiLieAlgebraPullbackLieEquiv hD hD' hDD' s) =
      h.preservesDistributionLieEquiv hDD' (hD'.contactVectorFieldLieEquiv s) := by
  rw [jacobiLieAlgebraPullbackLieEquiv, LieEquiv.trans_apply, LieEquiv.apply_symm_apply,
    LieEquiv.trans_apply]

/-- **The pullback of the class of a vector field is the class of its pullback**:
`h^* [V] = [h^* V]` for every smooth vector field `V` on `N`. -/
@[simp]
theorem jacobiLieAlgebraPullbackLieEquiv_mkQ (V : (LieAlgebroid.tangent J N).Sections) :
    h.jacobiLieAlgebraPullbackLieEquiv hD hD' hDD' (hD'.mkQ V) =
      hD.mkQ (h.vectorFieldPullbackLieEquiv V) := by
  rw [jacobiLieAlgebraPullbackLieEquiv, LieEquiv.trans_apply, LieEquiv.trans_apply,
    IsContactDistribution.contactVectorFieldLieEquiv_symm_apply,
    IsContactDistribution.mkQ_eq_mkQ_iff]
  intro x
  rw [coe_sectionsEquiv_preservesDistributionLieEquiv,
    coe_sectionsEquiv_vectorFieldPullbackLieEquiv,
    VectorField.mpullback_apply, VectorField.mpullback_apply, ← map_sub]
  -- The contact vector field `X_V` of `[V]` is congruent to `V` modulo `ξ'`.
  exact h.inverse_mfderiv_apply_mem (by simp) hDD'
    (hD'.mkQ_eq_mkQ_iff.1 (hD'.mkQ_contactVectorFieldLieEquiv (hD'.mkQ V)) (h x))

/-- The value at `x` of the pullback of a section `s` of the contact line of `ξ'` is `s (h x)`,
read in `T_x M ⧸ ξ_x` through the isomorphism induced by `dh_x`. -/
@[simp]
theorem mfderivQuotientEquiv_jacobiLieAlgebraPullbackLieEquiv_apply (s : hD'.JacobiLieAlgebra)
    (x : M) :
    (h.isLocalDiffeomorph x).mfderivQuotientEquiv (by simp)
        (Submodule.ext fun v ↦ (hDD' x v).trans Submodule.mem_comap.symm)
        (h.jacobiLieAlgebraPullbackLieEquiv hD hD' hDD' s x) = s (h x) := by
  obtain ⟨V, rfl⟩ := hD'.mkQ_surjective s
  rw [jacobiLieAlgebraPullbackLieEquiv_mkQ, IsContactDistribution.mkQ_apply,
    IsContactDistribution.mkQ_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
    IsLocalDiffeomorphAt.mfderivQuotientEquiv_mk, coe_sectionsEquiv_vectorFieldPullbackLieEquiv,
    h.mfderiv_apply_mpullback (by simp)]

/-- Pulling sections of the contact line back along the identity is the identity. -/
@[simp]
theorem jacobiLieAlgebraPullbackLieEquiv_refl
    (hDD : ∀ x v, v ∈ D x ↔
      mfderiv I I (Diffeomorph.refl I M ∞) x v ∈ D (Diffeomorph.refl I M ∞ x)) :
    (Diffeomorph.refl I M ∞).jacobiLieAlgebraPullbackLieEquiv hD hD hDD = LieEquiv.refl := by
  ext s : 1
  obtain ⟨V, rfl⟩ := hD.mkQ_surjective s
  rw [jacobiLieAlgebraPullbackLieEquiv_mkQ, vectorFieldPullbackLieEquiv_refl, LieEquiv.refl_apply,
    LieEquiv.refl_apply]

/-- Pulling sections of the contact line back along a composite of contactomorphisms is pulling
back along the second and then along the first. -/
theorem jacobiLieAlgebraPullbackLieEquiv_trans {E'' H'' P : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] [TopologicalSpace H'']
    {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P]
    [Nonempty P] [T2Space P] {D'' : Π z : P, Submodule ℝ (TangentSpace K z)}
    (hD'' : IsContactDistribution K ∞ D'') (h' : N ≃ₘ⟮J, K⟯ P)
    (hD'D'' : ∀ y w, w ∈ D' y ↔ mfderiv J K h' y w ∈ D'' (h' y))
    (hDD'' : ∀ x v, v ∈ D x ↔ mfderiv I K (h.trans h') x v ∈ D'' (h.trans h' x)) :
    (h.trans h').jacobiLieAlgebraPullbackLieEquiv hD hD'' hDD'' =
      (h'.jacobiLieAlgebraPullbackLieEquiv hD' hD'' hD'D'').trans
        (h.jacobiLieAlgebraPullbackLieEquiv hD hD' hDD') := by
  ext s : 1
  obtain ⟨V, rfl⟩ := hD''.mkQ_surjective s
  rw [LieEquiv.trans_apply, jacobiLieAlgebraPullbackLieEquiv_mkQ,
    jacobiLieAlgebraPullbackLieEquiv_mkQ, jacobiLieAlgebraPullbackLieEquiv_mkQ,
    vectorFieldPullbackLieEquiv_trans, LieEquiv.trans_apply]

/-- The inverse of the pullback of sections of the contact line along a contactomorphism `h` is
the pullback along `h⁻¹`. -/
theorem jacobiLieAlgebraPullbackLieEquiv_symm
    (hD'D : ∀ y w, w ∈ D' y ↔ mfderiv J I h.symm y w ∈ D (h.symm y)) :
    (h.jacobiLieAlgebraPullbackLieEquiv hD hD' hDD').symm =
      h.symm.jacobiLieAlgebraPullbackLieEquiv hD' hD hD'D := by
  ext t : 1
  obtain ⟨V, rfl⟩ := hD.mkQ_surjective t
  rw [LieEquiv.symm_apply_eq, jacobiLieAlgebraPullbackLieEquiv_mkQ,
    jacobiLieAlgebraPullbackLieEquiv_mkQ,
    vectorFieldPullbackLieEquiv_vectorFieldPullbackLieEquiv_symm]

/-- **Contact Hamiltonians under contactomorphisms.** Let `α` and `α'` be contact forms defining
`ξ` and `ξ'`, and let `h^* α' = g α`. If a section `s` of the contact line of `ξ'` has contact
Hamiltonian `H' = α'(s)`, then its pullback along `h` has contact Hamiltonian `(H' ∘ h) / g`. -/
theorem mul_jacobiLieAlgebraEquiv_jacobiLieAlgebraLieEquiv_jacobiLieAlgebraPullbackLieEquiv_apply
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) (hαD : α.kerDistribution = D)
    {α' : SmoothForm J N ℝ 1} (hα' : α'.IsContactForm) (hα'D' : α'.kerDistribution = D')
    {g : M → ℝ} (hg : ∀ x v, α'.val (h x) ![mfderiv I J h x v] = g x * α.val x ![v])
    (s : hD'.JacobiLieAlgebra) (x : M) :
    g x * α.jacobiLieAlgebraEquiv hα
        (hD.jacobiLieAlgebraLieEquiv hα hαD (h.jacobiLieAlgebraPullbackLieEquiv hD hD' hDD' s)) x =
      α'.jacobiLieAlgebraEquiv hα' (hD'.jacobiLieAlgebraLieEquiv hα' hα'D' s) (h x) := by
  obtain ⟨V, rfl⟩ := hD'.mkQ_surjective s
  rw [jacobiLieAlgebraPullbackLieEquiv_mkQ,
    IsContactDistribution.jacobiLieAlgebraEquiv_jacobiLieAlgebraLieEquiv_mkQ_apply,
    IsContactDistribution.jacobiLieAlgebraEquiv_jacobiLieAlgebraLieEquiv_mkQ_apply, ← hg,
    coe_sectionsEquiv_vectorFieldPullbackLieEquiv, h.mfderiv_apply_mpullback (by simp)]

end Diffeomorph
