/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Pairing.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
public import TauCeti.NumberTheory.NumberField.CMField.PELData

/-!
# The laws of the class of a theta embedding for PEL data

Let `D` be PEL data over a CM field `E` (`TauCeti.PELData`), with its integer `β` satisfying
`conj β = 1 - β`, and let `G` be a commutative group scheme over `S` with an action
`ρ : 𝓞 E →+* End (CommGrp.mk G)` of `𝓞_E`, as for abelian schemes with `𝓞_E`-action (base changes
of such actions are given by `TauCeti.GroupScheme.endBaseChange`). The endomorphism `ρ a` acts on
`T`-points by `x ↦ x ≫ (ρ a).asHom.hom.hom.hom`, written `a x` below. A class `c` of line bundles
on `G` (for instance the class of the line bundle of a projective embedding by theta coordinates)
*has the class laws for `D`* (`TauCeti.PELData.HasClassLaws`) if

* `c` satisfies the parallelogram law
  (`TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw`);
* `1 - β`, the conjugate of `β`, is adjoint to `β` for the pairing of `c`:
  `⟨β x, y⟩_c = ⟨x, (1 - β) y⟩_c`;
* the pairing determines the pull-backs of `c` up to its pull-back along the unit point:
  `y^*c = ⟨β y, y⟩_c + 0^*c`.

These are the conditions on the class `[N]` of the projective embedding of a theta family. The
Picard group is written multiplicatively in the code, so `+` above is `*` there.

## Main results

* `TauCeti.PELData.HasClassLaws.pairing_pow_beta`: `⟨βᵏ x, y⟩_c = ⟨x, (1 - β)ᵏ y⟩_c`.
* `TauCeti.PELData.HasClassLaws.pullback_beta_add_one`: `(β + 1)^*c = c + c + β^*c` for a class
  trivial along the unit section.
* `TauCeti.PELData.HasClassLaws.eq_pullback_of_pairing_eq`: a homomorphism that commutes with `β`
  and respects the pairings of two classes with the class laws, both trivial along the unit
  section, pulls one class back to the other.

## Provenance

The definition follows `New.PEL.HasClassLaws` (with `New.PEL.HasClassLaws.parallelogramLaw`,
`pairing_smul_beta` and `atPoint_eq`) in `Lib/Shimura/ThetaModuli/PELThetaTori.lean` of the folder
`grh` of https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207
(Apache 2.0, Copyright 2026 Anthropic, PBC). The derived identities are new, except
`eq_pullback_of_pairing_eq`, adapted from
`New.ThetaObject.HasSpanningCoords.eq_and_comp_toFamily_eq_of_hom` in
`src/Lib/Shimura/ThetaModuli/ThetaFamilyRigidity.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0).
-/

public section

open CategoryTheory MonObj NumberField

open scoped CategoryTheory.MonObj

namespace TauCeti

namespace PELData

open AlgebraicGeometry.LineBundleClass

universe u v w

variable {E : Type u} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type v} [Fintype n]

/-- **The class laws for PEL data.** A line bundle class `c` on a commutative group scheme `G`
over `S` with an action `ρ` of `𝓞_E` has the class laws for the PEL data `D` if it satisfies the
parallelogram law, `1 - β` is adjoint to `β` for its pairing, `⟨β x, y⟩_c = ⟨x, (1 - β) y⟩_c`,
and its pull-back along every point `y` is `⟨β y, y⟩_c + 0^*c`, for all points `x, y` with values
in any scheme over `S`. -/
structure HasClassLaws (D : PELData E Φ φ₀ n) {S : AlgebraicGeometry.Scheme.{w}} {G : Over S}
    [GrpObj G] [IsCommMonObj G] (ρ : 𝓞 E →+* End (CommGrp.mk G))
    (c : AlgebraicGeometry.LineBundleClass G.left) : Prop where
  /-- The class satisfies the parallelogram law. -/
  parallelogramLaw : ParallelogramLaw c
  /-- `1 - β`, the conjugate of `β`, is adjoint to `β` for the pairing of the class. -/
  pairing_beta {T : Over S} (x y : T ⟶ G) :
    pairing c (x ≫ (ρ D.beta).asHom.hom.hom.hom) y =
      pairing c x (y ≫ (ρ (1 - D.beta)).asHom.hom.hom.hom)
  /-- The pull-back along a point `y` is `⟨β y, y⟩` plus the pull-back along the unit point. -/
  pullback_eq {T : Over S} (y : T ⟶ G) :
    pullback y.left c =
      pairing c (y ≫ (ρ D.beta).asHom.hom.hom.hom) y * pullback (1 : T ⟶ G).left c

namespace HasClassLaws

variable {D : PELData E Φ φ₀ n} {S : AlgebraicGeometry.Scheme.{w}} {G : Over S} [GrpObj G]
  [IsCommMonObj G] {ρ : 𝓞 E →+* End (CommGrp.mk G)} {c : AlgebraicGeometry.LineBundleClass G.left}

/-- `(1 - β)ᵏ` is adjoint to `βᵏ` for the pairing: `⟨βᵏ x, y⟩_c = ⟨x, (1 - β)ᵏ y⟩_c`. -/
theorem pairing_pow_beta (h : D.HasClassLaws ρ c) {T : Over S} (k : ℕ) (x y : T ⟶ G) :
    pairing c (x ≫ (ρ (D.beta ^ k)).asHom.hom.hom.hom) y =
      pairing c x (y ≫ (ρ ((1 - D.beta) ^ k)).asHom.hom.hom.hom) := by
  let φ : End (CommGrp.mk G) →* End G := (CommGrp.forget (Over S)).mapEnd _
  -- `rfl`: `Functor.mapEnd_apply_asHom` and `CommGrp.forget_map` leave this goal with `G` seen as
  -- `(CommGrp.forget (Over S)).obj (CommGrp.mk G)` on one side, which is only definitionally `G`.
  have hφ (a : 𝓞 E) : (φ (ρ a)).asHom = (ρ a).asHom.hom.hom.hom := rfl
  have := pairing_comp_pow_eq_of_adjoint c (f := φ (ρ D.beta)) (g := φ (ρ (1 - D.beta)))
    (fun x y ↦ by simpa only [hφ] using h.pairing_beta x y) k x y
  rwa [← map_pow φ, ← map_pow φ, ← map_pow ρ, ← map_pow ρ, hφ, hφ] at this

/-- **The class law at the identity point.** A class `c` with the class laws that is trivial along
the unit section satisfies `(β + 1)^*c = c + c + β^*c`. -/
theorem pullback_beta_add_one (h : D.HasClassLaws ρ c) (hunit : pullback η[G].left c = 1) :
    pullback (ρ (D.beta + 1)).asHom.hom.hom.hom.left c =
      c * c * pullback (ρ D.beta).asHom.hom.hom.hom.left c := by
  have h1 := h.pullback_eq (𝟙 G)
  have hadd : (ρ (D.beta + 1)).asHom.hom.hom.hom = (ρ D.beta).asHom.hom.hom.hom * 𝟙 G := by
    rw [map_add, map_one, End.add_asHom, CommGrp.add_hom_hom_hom, End.one_asHom]
    -- the sum of homomorphisms of commutative group objects is the pointwise product
    rfl
  rw [pairing_def, pullback_one_point hunit, Category.id_comp, Over.id_left, pullback_id,
    _root_.mul_one, _root_.mul_one, eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq] at h1
  rw [hadd, h1]

/-- **The pairing determines a class with the class laws.** Let `c` and `c'` have the class laws for
`D` on commutative group schemes `G` and `G'` over `S`, both trivial along the unit section. A
homomorphism `f : G ⟶ G'` that commutes with `β` and carries the pairing of `c` to the pairing of
`c'` pulls `c'` back to `c`. Over a base with trivial Picard group, for instance a local ring, the
conditions on the unit sections hold automatically. -/
theorem eq_pullback_of_pairing_eq {G' : Over S} [GrpObj G'] [IsCommMonObj G']
    {ρ' : 𝓞 E →+* End (CommGrp.mk G')} {c' : AlgebraicGeometry.LineBundleClass G'.left}
    (h : D.HasClassLaws ρ c) (h' : D.HasClassLaws ρ' c') (hunit : pullback η[G].left c = 1)
    (hunit' : pullback η[G'].left c' = 1) (f : G ⟶ G')
    (hf : (ρ D.beta).asHom.hom.hom.hom ≫ f = f ≫ (ρ' D.beta).asHom.hom.hom.hom)
    (hpair : ∀ ⦃T : Over S⦄ (x y : T ⟶ G), pairing c x y = pairing c' (x ≫ f) (y ≫ f)) :
    c = pullback f.left c' := by
  have hc := h.pullback_eq (𝟙 G)
  have hc' := h'.pullback_eq f
  rw [Over.id_left, pullback_id, Category.id_comp, hpair, Category.id_comp, hf] at hc
  -- the pull-backs along the unit points are trivial
  rw [hc, hc', pullback_one_point hunit, pullback_one_point hunit']

end HasClassLaws

end PELData

end TauCeti
