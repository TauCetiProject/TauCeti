/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.Quotient.Descent

/-!
# Quotients of a torus whose orbits are the cosets of a larger lattice

Let `L ≤ L'` be submodules of a module `E`, and let a group `Γ` act on the quotient
`T = AddAction.orbitRel.Quotient L E` so that two classes `[v]` and `[w]` lie in one orbit exactly
when `w - v ∈ L'`. Translations of a torus `E / L` by the elements of a finite subgroup `L' / L` are
the basic example, but `Γ` need not be `L' / L`: a cyclic group of roots of unity acting on a
central fibre by translations by multiples of a torsion point is another. The orbit space `T / Γ`
is then `E / L'`. For any topology on `E` this is a homeomorphism
(`Submodule.orbitRelQuotientOrbitRelQuotientHomeomorph`, in
`TauCeti.Topology.Algebra.Module.Quotient`), sending the orbit of `[v]` to the class of `v` modulo
`L'`.

When `E` is a locally compact normed space over `𝕜` and `L` and `L'` are discrete, both quotients
of `E` are `C^n` manifolds. If the orbit space `T / Γ` carries an atlas for which the orbit map
`T → T / Γ` is a `C^n` local diffeomorphism, as Mathlib's quotient atlas does for a free, properly
discontinuous action by `C^n` maps, the homeomorphism is a `C^n` diffeomorphism
(`Submodule.orbitRelQuotientOrbitRelQuotientDiffeomorph`): both directions are smooth because their
composites with the orbit maps are. For a finite-dimensional complex vector space and `n = ω`
this identifies the quotient of a complex torus by such an action biholomorphically with the
complex torus of the larger lattice.

## Main definitions

* `Submodule.orbitRelQuotientOrbitRelQuotientDiffeomorph`: the homeomorphism
  `(E / L) / Γ ≃ₜ E / L'` as a `C^n` diffeomorphism.

## References

* C. Birkenhake and H. Lange, *Complex Abelian Varieties*, second edition, Grundlehren der
  mathematischen Wissenschaften 302, Springer, 2004, Chapter 1, Section 1.2 (isogenies of complex
  tori).
-/

public section

open MulAction
open scoped Manifold ContDiff

namespace Submodule

section Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [LocallyCompactSpace E] {R : Type*} [Ring R] [Module R E]
  {L L' : Submodule R E} [DiscreteTopology L] [DiscreteTopology L'] {n : ℕ∞ω}
  {Γ : Type*} [Group Γ] [MulAction Γ (AddAction.orbitRel.Quotient L E)]
  [ChartedSpace E (orbitRel.Quotient Γ (AddAction.orbitRel.Quotient L E))]

variable (L L' Γ) in
/-- **The quotient of a torus by an action whose orbits are the cosets of a larger lattice.** Let
`L ≤ L'` be discrete submodules of a locally compact normed space `E`, and let `Γ` act on `E / L`
so that `[v]` and `[w]` lie in one orbit exactly when `w - v ∈ L'`. If the orbit space
`(E / L) / Γ` carries an atlas for which the orbit map `E / L → (E / L) / Γ` is a `C^n` local
diffeomorphism, as Mathlib's quotient atlas does for a free, properly discontinuous action by
`C^n` maps (`TauCeti.isLocalDiffeomorph_quotientMk`), then `(E / L) / Γ` is `C^n` diffeomorphic to
`E / L'` by the map sending the orbit of `[v]` to the class of `v`. For lattices in a
finite-dimensional complex vector space and `n = ω` this is a biholomorphism of complex
manifolds. -/
noncomputable def orbitRelQuotientOrbitRelQuotientDiffeomorph
    (h : ∀ v w : E, (_root_.Quotient.mk _ w : AddAction.orbitRel.Quotient L E) ∈
      orbit Γ (_root_.Quotient.mk _ v) ↔ w - v ∈ L')
    (hq : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) n
      (_root_.Quotient.mk (orbitRel Γ (AddAction.orbitRel.Quotient L E)))) :
    Diffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) (orbitRel.Quotient Γ (AddAction.orbitRel.Quotient L E))
      (AddAction.orbitRel.Quotient L' E) n where
  toEquiv := (orbitRelQuotientOrbitRelQuotientHomeomorph L L' Γ h).toEquiv
  contMDiff_toFun := by
    -- Read through the orbit map of `Γ`, the map is the reduction `E / L → E / L'`.
    refine (hq.contMDiff_comp_iff _root_.Quotient.mk_surjective le_rfl).1 <|
      (L.contMDiff_orbitRelQuotientMap L' LinearMap.id
        (L.le_of_mem_orbit_orbitRelQuotient_mk_iff h) contDiff_id).congr fun x ↦ ?_
    induction x using _root_.Quotient.inductionOn with | h v =>
    simp
  contMDiff_invFun := by
    -- Read through the orbit map of `L'`, the inverse is the composite of the two orbit maps.
    refine (TauCeti.isLocalDiffeomorph_addQuotientMk.contMDiff_comp_iff
      _root_.Quotient.mk_surjective le_rfl).1 <|
      (hq.contMDiff.comp TauCeti.isLocalDiffeomorph_addQuotientMk.contMDiff).congr fun v ↦ ?_
    simp

variable (h : ∀ v w : E, (_root_.Quotient.mk _ w : AddAction.orbitRel.Quotient L E) ∈
  orbit Γ (_root_.Quotient.mk _ v) ↔ w - v ∈ L')
  (hq : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) n
    (_root_.Quotient.mk (orbitRel Γ (AddAction.orbitRel.Quotient L E))))

/-- As a map, the diffeomorphism `(E / L) / Γ ≃ E / L'` is the homeomorphism
`Submodule.orbitRelQuotientOrbitRelQuotientHomeomorph`. -/
@[simp]
theorem coe_orbitRelQuotientOrbitRelQuotientDiffeomorph :
    ⇑(orbitRelQuotientOrbitRelQuotientDiffeomorph L L' Γ h hq) =
      orbitRelQuotientOrbitRelQuotientHomeomorph L L' Γ h :=
  (rfl)

/-- As a map, the inverse of the diffeomorphism `(E / L) / Γ ≃ E / L'` is the inverse of the
homeomorphism `Submodule.orbitRelQuotientOrbitRelQuotientHomeomorph`. -/
@[simp]
theorem coe_orbitRelQuotientOrbitRelQuotientDiffeomorph_symm :
    ⇑(orbitRelQuotientOrbitRelQuotientDiffeomorph L L' Γ h hq).symm =
      (orbitRelQuotientOrbitRelQuotientHomeomorph L L' Γ h).symm :=
  (rfl)

end Manifold

end Submodule
