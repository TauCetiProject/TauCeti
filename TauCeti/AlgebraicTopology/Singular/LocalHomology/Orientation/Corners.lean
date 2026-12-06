/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Pairing
public import TauCeti.Geometry.Manifold.Boundary.FundamentalGroupoid
public import TauCeti.Geometry.Manifold.Boundary.Interior

/-!
# The orientation local system of a manifold with boundary or corners

Let `M` be a Hausdorff charted space modelled with corners, through `I`, on a real normed space
`E` of finite dimension `d`: for instance a topological manifold with boundary, modelled on the
half-space `𝓡∂ d`. Its interior `M° = I.interior M` is a manifold without boundary modelled on
`E` (`ModelWithCorners.instChartedSpaceInterior`), whose integral orientation local system
`or_{M°}` has fibres `H_d(M°, M° ∖ {x}; ℤ)` (`TauCeti.localHomologySystem`). At a boundary point
`x` of `M` the ordinary local homology `H_d(M, M ∖ {x}; ℤ)` is not the right fibre: it is zero,
since a half-ball about `x` with `x` removed is contractible. Instead, the inclusion of the
interior induces an equivalence of fundamental groupoids
(`ModelWithCorners.interiorFundamentalGroupoidEquivalence`), so `or_{M°}` extends to `M`, uniquely
up to unique isomorphism. This file defines that extension `or_M = I.orientationLocalSystem M d`,
by composing with the inverse of this single equivalence, as a local coefficient system on `M`
(`TauCeti.LocalCoefficientSystem`). Neither compactness of `M` nor a collar of its boundary is
used.

The extension is pinned by its restriction to the interior: the comparison
`val^* or_M ≅ or_{M°}` (`ModelWithCorners.orientationLocalSystemInteriorIso`) comes from the unit
of the equivalence, and for every local system `G` on `M` restriction to the interior is a
bijection from isomorphisms `G ≅ or_M` to isomorphisms `val^* G ≅ or_{M°}`
(`ModelWithCorners.orientationLocalSystemIsoEquiv`).

For `d = dim E` every fibre of `or_M` is infinite cyclic, with two generators exchanged by
negation. The canonical self-pairing `or_M(x) ⊗ or_M(x) ≃ ℤ`
(`ModelWithCorners.orientationLocalSystemPairing`) sends `o ⊗ o` to `1` for each generator `o`,
which characterizes it. It needs no orientation of `M`, is preserved by transport along paths, and
at interior points agrees with the pairing `TauCeti.localOrientationPairing` of the interior. For
spaces in the lowest universe it trivializes the tensor square of `or_M`
(`ModelWithCorners.orientationLocalSystemTensorSelfIso`), and the inverse image of `1` is the
canonical section `o ⊗ o` of the tensor square.

## Main definitions

* `ModelWithCorners.orientationLocalSystem`: the integral orientation local system of a manifold
  with corners.
* `ModelWithCorners.orientationLocalSystemInteriorIso`: its restriction to the interior is the
  orientation local system of the interior.
* `ModelWithCorners.orientationLocalSystemIsoEquiv`: an isomorphism with `or_M` is determined by
  its restriction to the interior, and every comparison on the interior extends.
* `ModelWithCorners.orientationLocalSystemPairing`: the pairing `or_M(x) ⊗ or_M(x) ≃ ℤ`.
* `ModelWithCorners.orientationLocalSystemTensorSelfIso`: the tensor square of `or_M` is the
  constant system on `ℤ`.

## Main results

* `ModelWithCorners.orientationLocalSystemPairing_tmul_self`: the pairing sends `o ⊗ o` to `1` for
  every generator `o` of a fibre, and
  `ModelWithCorners.eq_orientationLocalSystemPairing_of_tmul_self`: this characterizes it.
* `ModelWithCorners.orientationLocalSystemPairing_map_tmul`: transport preserves the pairing.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3 (local orientations; a manifold with boundary is
  oriented through its interior) and Section 3.H (the orientation local system).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module TauCeti
open scoped TensorProduct

universe w

namespace ModelWithCorners

variable {E : Type w} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type w) [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M]

/-- **The orientation local system of a manifold with corners.** For a Hausdorff charted space `M`
modelled with corners on a finite-dimensional real space `E`: the system of local homology groups
`H_d(M°, M° ∖ {x}; ℤ)` of the interior, transported to `M` along the inverse of the interior
equivalence of fundamental groupoids `ModelWithCorners.interiorFundamentalGroupoidEquivalence`. For
`d = dim E` it is the integral orientation local system of `M`. Its fibre at `x` is the local
homology of the interior at the interior point that the equivalence attaches to `x`
(`ModelWithCorners.orientationLocalSystem_obj`); the body is exposed so that consumers compute with
the fibres and transports as local homology of the interior. -/
@[expose]
def orientationLocalSystem (d : ℕ) : LocalCoefficientSystem.{0, w, w} ℤ (TopCat.of M) :=
  (I.interiorFundamentalGroupoidEquivalence M).inverse ⋙
    localHomologySystem (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) (I.interior M) E d

/-- **The restriction of the orientation local system to the interior.** Along the inclusion of the
interior, the orientation local system of `M` restricts to the orientation local system of the
interior: the comparison `val^* or_M ≅ or_{M°}` given by the unit of the interior equivalence of
fundamental groupoids. -/
def orientationLocalSystemInteriorIso (d : ℕ) :
    (I.interiorFundamentalGroupoidEquivalence M).functor ⋙ I.orientationLocalSystem M d ≅
      localHomologySystem (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ))
        (I.interior M) E d :=
  (I.interiorFundamentalGroupoidEquivalence M).funInvIdAssoc _

/-- The component of the interior comparison at an interior point `x` is the transport of local
homology of the interior along the inverse unit of the interior equivalence. -/
@[simp]
theorem orientationLocalSystemInteriorIso_hom_app (d : ℕ)
    (x : FundamentalGroupoid (I.interior M)) :
    (I.orientationLocalSystemInteriorIso M d).hom.app x =
      localHomologyTransport (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ))
        (I.interior M) E d ((I.interiorFundamentalGroupoidEquivalence M).unitInv.app x) :=
  Equivalence.funInvIdAssoc_hom_app _ _ x

/-- **Isomorphisms with the orientation local system are determined on the interior.** For a local
system `G` on `M`, restricting to the interior and composing with the interior comparison
`ModelWithCorners.orientationLocalSystemInteriorIso` is a bijection from isomorphisms
`G ≅ or_M` to isomorphisms `val^* G ≅ or_{M°}`
(`ModelWithCorners.orientationLocalSystemIsoEquiv_apply`). So a local system whose restriction to
the interior is the orientation local system of the interior is the orientation local system of
`M`, through exactly one isomorphism compatible with the two comparisons. -/
def orientationLocalSystemIsoEquiv (d : ℕ)
    (G : LocalCoefficientSystem.{0, w, w} ℤ (TopCat.of M)) :
    (G ≅ I.orientationLocalSystem M d) ≃
      ((I.interiorFundamentalGroupoidEquivalence M).functor ⋙ G ≅
        localHomologySystem (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ))
          (I.interior M) E d) :=
  (I.interiorFundamentalGroupoidEquivalence M).congrLeft.fullyFaithfulInverse.isoEquiv.trans
    (Iso.isoCongrRight (I.orientationLocalSystemInteriorIso M d))

/-- The bijection `ModelWithCorners.orientationLocalSystemIsoEquiv` restricts an isomorphism to the
interior and composes it with the interior comparison. -/
@[simp]
theorem orientationLocalSystemIsoEquiv_apply (d : ℕ)
    {G : LocalCoefficientSystem.{0, w, w} ℤ (TopCat.of M)}
    (f : G ≅ I.orientationLocalSystem M d) :
    I.orientationLocalSystemIsoEquiv M d G f =
      Functor.isoWhiskerLeft (I.interiorFundamentalGroupoidEquivalence M).functor f ≪≫
        I.orientationLocalSystemInteriorIso M d := by
  ext1
  simp only [orientationLocalSystemIsoEquiv, Iso.isoCongrRight, Iso.isoCongr, Iso.refl_symm,
    Iso.refl_trans, Equiv.trans_apply, Equiv.coe_fn_mk, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Iso.cancel_iso_hom_right]
  rw [Functor.FullyFaithful.isoEquiv_apply, Functor.mapIso_hom]
  simp only [Equivalence.congrLeft_inverse, Functor.whiskeringLeft_obj_map]

variable {I M}

/-! ### The fibres and their generators -/

/-- The fibre of the orientation local system at `x` is the local homology of the interior at the
interior point attached to `x` by the interior equivalence of fundamental groupoids. -/
theorem orientationLocalSystem_obj (d : ℕ) (x : FundamentalGroupoid M) :
    (I.orientationLocalSystem M d).obj x =
      localHomology (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ))
        ({((I.interiorFundamentalGroupoidEquivalence M).inverse.obj x).as} : Set (I.interior M))
        d :=
  (rfl)

/-- The transport of the orientation local system along a path class is the transport of local
homology of the interior along its image under the inverse of the interior equivalence. -/
theorem orientationLocalSystem_map (d : ℕ) {x y : FundamentalGroupoid M} (γ : x ⟶ y) :
    (I.orientationLocalSystem M d).map γ =
      localHomologyTransport (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ))
        (I.interior M) E d ((I.interiorFundamentalGroupoidEquivalence M).inverse.map γ) :=
  (rfl)

/-- **The fibres are infinite cyclic.** For `d = dim E`, every fibre of the orientation local
system of `M` has a generator. -/
theorem exists_span_eq_top_orientationLocalSystem_obj {d : ℕ} (hd : finrank ℝ E = d)
    (x : FundamentalGroupoid M) :
    ∃ o : (I.orientationLocalSystem M d).obj x, Submodule.span ℤ {o} = ⊤ := by
  obtain ⟨o⟩ := LocalOrientation.nonempty hd
    ((I.interiorFundamentalGroupoidEquivalence M).inverse.obj x).as
  exact ⟨o.val, (isLocalOrientation_iff_span_eq_top _ _ _).1 o.property⟩

/-- **A generator of a fibre is determined up to sign.** For `d = dim E`, two generators `o` and
`o'` of a fibre of the orientation local system of `M` satisfy `o' = o` or `o' = -o`. -/
theorem eq_or_eq_neg_of_span_eq_top_orientationLocalSystem_obj {d : ℕ} (hd : finrank ℝ E = d)
    {x : FundamentalGroupoid M} {o o' : (I.orientationLocalSystem M d).obj x}
    (ho : Submodule.span ℤ {o} = ⊤) (ho' : Submodule.span ℤ {o'} = ⊤) : o' = o ∨ o' = -o :=
  (LocalOrientation.eq_or_eq_neg_of_finrank_eq hd
    ⟨o, (isLocalOrientation_iff_span_eq_top _ _ _).2 ho⟩
    ⟨o', (isLocalOrientation_iff_span_eq_top _ _ _).2 ho'⟩).imp
      (congrArg Subtype.val) (congrArg Subtype.val)

/-! ### The self-pairing -/

/-- **The orientation pairing of a manifold with corners.** For `d = dim E`, the fibre `or_M(x)` of
the orientation local system is paired with itself by `c • o ⊗ c' • o ↦ c * c'` for a generator
`o`, independently of `o` and with no orientation of `M`: this is the pairing
`TauCeti.localOrientationPairing` of the interior at the interior point attached to `x`. -/
def orientationLocalSystemPairing {d : ℕ} (hd : finrank ℝ E = d) (x : FundamentalGroupoid M) :
    (I.orientationLocalSystem M d).obj x ⊗[ℤ] (I.orientationLocalSystem M d).obj x ≃+ ℤ :=
  localOrientationPairing hd ((I.interiorFundamentalGroupoidEquivalence M).inverse.obj x).as

/-- **Normalization.** The orientation pairing sends `o ⊗ o` to `1` for every generator `o` of the
fibre. -/
@[simp]
theorem orientationLocalSystemPairing_tmul_self {d : ℕ} (hd : finrank ℝ E = d)
    {x : FundamentalGroupoid M} {o : (I.orientationLocalSystem M d).obj x}
    (ho : Submodule.span ℤ {o} = ⊤) :
    I.orientationLocalSystemPairing hd x (o ⊗ₜ o) = 1 :=
  localOrientationPairing_tmul_self hd ⟨o, (isLocalOrientation_iff_span_eq_top _ _ _).2 ho⟩

/-- The orientation pairing of integral multiples of a generator `o` multiplies the multiplicities.
In particular a simultaneous sign change of both arguments preserves it. -/
@[simp]
theorem orientationLocalSystemPairing_zsmul_tmul_zsmul {d : ℕ} (hd : finrank ℝ E = d)
    {x : FundamentalGroupoid M} {o : (I.orientationLocalSystem M d).obj x}
    (ho : Submodule.span ℤ {o} = ⊤) (c c' : ℤ) :
    I.orientationLocalSystemPairing hd x ((c • o) ⊗ₜ (c' • o)) = c * c' :=
  localOrientationPairing_zsmul_tmul_zsmul hd
    ⟨o, (isLocalOrientation_iff_span_eq_top _ _ _).2 ho⟩ c c'

/-- The orientation pairing is symmetric. -/
theorem orientationLocalSystemPairing_comm {d : ℕ} (hd : finrank ℝ E = d)
    {x : FundamentalGroupoid M} (a b : (I.orientationLocalSystem M d).obj x) :
    I.orientationLocalSystemPairing hd x (b ⊗ₜ a) =
      I.orientationLocalSystemPairing hd x (a ⊗ₜ b) :=
  localOrientationPairing_comm hd a b

/-- **Uniqueness of the orientation pairing.** An additive map on the tensor square of a fibre of
the orientation local system sending `o ⊗ o` to `1` for one generator `o` is the orientation
pairing. -/
theorem eq_orientationLocalSystemPairing_of_tmul_self {d : ℕ} (hd : finrank ℝ E = d)
    {x : FundamentalGroupoid M} {o : (I.orientationLocalSystem M d).obj x}
    (ho : Submodule.span ℤ {o} = ⊤)
    (f : (I.orientationLocalSystem M d).obj x ⊗[ℤ] (I.orientationLocalSystem M d).obj x →+ ℤ)
    (hf : f (o ⊗ₜ o) = 1) :
    f = (I.orientationLocalSystemPairing hd x).toAddMonoidHom :=
  eq_localOrientationPairing_of_tmul_self hd
    ⟨o, (isLocalOrientation_iff_span_eq_top _ _ _).2 ho⟩ f hf

/-- **Transport invariance of the orientation pairing.** Transport of the orientation local system
of `M` along a path class preserves the orientation pairing. -/
@[simp]
theorem orientationLocalSystemPairing_map_tmul {d : ℕ} (hd : finrank ℝ E = d)
    {x y : FundamentalGroupoid M} (γ : x ⟶ y) (a b : (I.orientationLocalSystem M d).obj x) :
    I.orientationLocalSystemPairing hd y
        ((I.orientationLocalSystem M d).map γ a ⊗ₜ (I.orientationLocalSystem M d).map γ b) =
      I.orientationLocalSystemPairing hd x (a ⊗ₜ b) :=
  localOrientationPairing_localHomologyTransport_tmul hd
    ((I.interiorFundamentalGroupoidEquivalence M).inverse.map γ) a b

/-- **The pairing at interior points.** At an interior point `x`, the comparison
`or_M(x) ≅ or_{M°}(x)` with the orientation local system of the interior carries the orientation
pairing of `M` to the orientation pairing `TauCeti.localOrientationPairing` of the interior. -/
theorem localOrientationPairing_orientationLocalSystemInteriorIso_tmul {d : ℕ}
    (hd : finrank ℝ E = d) (x : FundamentalGroupoid (I.interior M))
    (a b : (I.orientationLocalSystem M d).obj
      ((I.interiorFundamentalGroupoidEquivalence M).functor.obj x)) :
    localOrientationPairing hd x.as
        ((I.orientationLocalSystemInteriorIso M d).hom.app x a ⊗ₜ
          (I.orientationLocalSystemInteriorIso M d).hom.app x b) =
      I.orientationLocalSystemPairing hd
        ((I.interiorFundamentalGroupoidEquivalence M).functor.obj x) (a ⊗ₜ b) :=
  localOrientationPairing_map_tmul hd hd ((I.orientationLocalSystemInteriorIso M d).app x) a b

/-! ### The tensor square -/

section TensorSquare

variable {E : Type} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M]

/-- **The tensor square of the orientation local system is constant.** For `d = dim E`, the
orientation pairing trivializes the tensor square of the orientation local system of a manifold
with corners: it is isomorphic to the constant system on the coefficients. No orientation of `M` is
chosen. The spaces lie in the lowest universe, where the monoidal structure of `ModuleCat ℤ`
lives. -/
def orientationLocalSystemTensorSelfIso {d : ℕ} (hd : finrank ℝ E = d) :
    I.orientationLocalSystem M d ⊗ I.orientationLocalSystem M d ≅
      (Functor.const (FundamentalGroupoid M)).obj (ModuleCat.of ℤ (ULift.{0} ℤ)) :=
  -- The functor-category tensor product is computed objectwise, so the tensor square of the
  -- composite of the inverse equivalence with `or_{M°}` is its composite with the tensor square
  -- of `or_{M°}`, and the composite with a constant functor is constant.
  Functor.isoWhiskerLeft (I.interiorFundamentalGroupoidEquivalence M).inverse
    (localHomologySystemTensorSelfIso (M := I.interior M) hd)

/-- The trivialization of the tensor square of the orientation local system is the orientation
pairing. -/
theorem orientationLocalSystemTensorSelfIso_hom_app_tmul {d : ℕ} (hd : finrank ℝ E = d)
    (x : FundamentalGroupoid M) (a b : (I.orientationLocalSystem M d).obj x) :
    ((I.orientationLocalSystemTensorSelfIso hd).hom.app x).hom (a ⊗ₜ b) =
      ULift.up (I.orientationLocalSystemPairing hd x (a ⊗ₜ b)) :=
  localHomologySystemTensorSelfIso_hom_app_tmul hd
    ((I.interiorFundamentalGroupoidEquivalence M).inverse.obj x) a b

/-- **The canonical section of the tensor square.** The inverse trivialization sends `1` to
`o ⊗ o`, for either generator `o` of the fibre at `x`. These elements form a transport-invariant
section of the tensor square of the orientation local system, defined without choosing an
orientation. -/
theorem orientationLocalSystemTensorSelfIso_inv_app_one {d : ℕ} (hd : finrank ℝ E = d)
    (x : FundamentalGroupoid M) {o : (I.orientationLocalSystem M d).obj x}
    (ho : Submodule.span ℤ {o} = ⊤) :
    ((I.orientationLocalSystemTensorSelfIso hd).inv.app x).hom (ULift.up 1) = o ⊗ₜ o :=
  localHomologySystemTensorSelfIso_inv_app_one hd
    ((I.interiorFundamentalGroupoidEquivalence M).inverse.obj x)
    ⟨o, (isLocalOrientation_iff_span_eq_top _ _ _).2 ho⟩

end TensorSquare

end ModelWithCorners
