/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.Basic

/-!
# The coarse moduli scheme of a representable moduli problem

Let `𝒫` be a moduli problem on `Ell/B` represented by an elliptic curve `E` over a `B`-scheme `M`.
Then `M`, the fine moduli scheme of `𝒫`, is also its coarse moduli scheme: a level structure is
classified by the morphism of bases underlying the unique arrow of `Ell/B` which it corresponds to
(`TauCeti.AlgebraicGeometry.CoarseModuliData.ofRepresentableBy`). So every theorem on coarse moduli
schemes applies to fine ones. Morphisms to a fine moduli scheme classify level structures up to
isomorphism over every base, not only over algebraically closed fields
(`TauCeti.AlgebraicGeometry.ModuliProblem.homEquiv_symm_base_eq_iff`).

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, §8.1.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-- **Morphisms to a fine moduli scheme classify level structures up to isomorphism.** Let the
object `V` of `Ell/B` represent `P`. Two elliptic curves with level structure over a `B`-scheme `T`
define the same morphism from `T` to the base of `V` if and only if they are isomorphic over
`T`. -/
theorem ModuliProblem.homEquiv_symm_base_eq_iff {B : Scheme.{u}} {P : ModuliProblem B}
    {V : EllObj B} (r : P.RepresentableBy V) {T : Scheme.{u}} (s : T ⟶ B)
    (E E' : EllipticCurveGeom T) (α : P.obj (op ⟨_, s, E⟩)) (α' : P.obj (op ⟨_, s, E'⟩)) :
    (r.homEquiv.symm α).base = (r.homEquiv.symm α').base ↔
      ∃ σ : (⟨_, s, E⟩ : EllObj B) ≅ ⟨_, s, E'⟩, σ.hom.base = 𝟙 _ ∧ P.map σ.hom.op α' = α := by
  constructor
  · intro h
    let σ := EllObj.Hom.lift (r.homEquiv.symm α') (r.homEquiv.symm α) (𝟙 _)
      ((Category.id_comp _).trans h.symm)
    have hσ : σ.base = 𝟙 T := EllObj.Hom.lift_base _ _ _ _
    have : IsIso σ := (EllObj.isIso_iff_isIso_base _ σ).mpr (hσ ▸ inferInstance)
    refine ⟨asIso σ, hσ, r.homEquiv.symm.injective ?_⟩
    rw [asIso_hom, ← r.comp_homEquiv_symm]
    exact EllObj.Hom.lift_comp _ _ _ _
  · rintro ⟨σ, hσ, rfl⟩
    rw [← r.comp_homEquiv_symm, EllObj.comp_base, hσ, Category.id_comp]

namespace CoarseModuliData

variable {B : Scheme.{u}} {P : ModuliProblem B} {V : EllObj B} (r : P.RepresentableBy V)

/-- **A fine moduli scheme is a coarse moduli scheme.** If the object `V` of `Ell/B` represents `P`,
then its base is a coarse moduli scheme for `P`, and a level structure is classified by the morphism
of bases of the arrow to `V` which it corresponds to. -/
@[expose, simps]
noncomputable def ofRepresentableBy : CoarseModuliData P where
  M := V.base
  structureMap := V.structureMap
  classify X α := (r.homEquiv.symm α).base
  classify_over X α := (r.homEquiv.symm α).base_structureMap
  classify_natural f α := by rw [← r.comp_homEquiv_symm, EllObj.comp_base]
  universal Z g hg := by
    refine ⟨g V (r.homEquiv (𝟙 V)), fun X α ↦ ?_, fun φ hφ ↦ ?_⟩
    · rw [← hg, ← r.homEquiv_eq, Equiv.apply_symm_apply]
    · simpa using hφ V (r.homEquiv (𝟙 V))
  surjective_algClosed k _ _ t := by
    let f : (⟨_, t ≫ V.structureMap, V.curve.baseChange t⟩ : EllObj B) ⟶ V :=
      V.baseChangeHom (T := Over.mk (t ≫ V.structureMap)) (Over.homMk t)
    exact ⟨_, _, r.homEquiv f,
      (congrArg EllObj.Hom.base (r.homEquiv.symm_apply_apply f)).trans (V.baseChangeHom_base _)⟩
  injective_algClosed _ _ _ s E E' α α' h :=
    (ModuliProblem.homEquiv_symm_base_eq_iff r s E E' α α').mp h

/-- The universal level structure is classified by the identity of the fine moduli scheme. -/
theorem ofRepresentableBy_classify_homEquiv_id :
    (ofRepresentableBy r).classify V (r.homEquiv (𝟙 V)) = 𝟙 V.base :=
  congrArg EllObj.Hom.base (r.homEquiv.symm_apply_apply (𝟙 V))

end CoarseModuliData

end TauCeti.AlgebraicGeometry
