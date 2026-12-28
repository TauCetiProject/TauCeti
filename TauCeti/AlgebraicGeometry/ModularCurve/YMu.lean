/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Representability
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.ClassifyingPoint
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Smooth
import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.Representability

/-!
# The fine moduli scheme `Y_μ(N)`

Let `N ≥ 4` and let `B` be a scheme on which `N` is invertible, for instance `Spec ℤ[1/N]`. This
file constructs the curve `Y_μ(N)` over `B`: the fine moduli scheme of elliptic curves `E/S` over
`B` with a closed immersion of group schemes `μ_{N,S} ↪ E[N]`. It carries a universal elliptic curve
`E_μ` with a universal immersion `μ_N ↪ E_μ[N]`, of which every other pair `(E, α)` is the base
change along a unique morphism. The scheme `Y_μ(N)` is affine, surjective and smooth of relative
dimension one over `B`, and its formation commutes with every base change `B' ⟶ B`.

The base `B` need not contain a primitive `N`-th root of unity. If it has one, `ζ`, then
`(E, α) ↦ (E, α(ζ))` is an isomorphism from `Y_μ(N)` to the curve `Y₁(N)` of points of exact order
`N`. This isomorphism depends on the choice of `ζ`.

* **Existence.** Where `N` is invertible, the multiplicative level problem is relatively
  representable, finite étale over `Ell/B`, and rigid for `N ≥ 4`
  (`ModuliProblem.isRigid_multiplicativeLevel`). So it is representable by a scheme affine over `B`,
  by Theorem 4.7.0 of Katz and Mazur
  (`ModuliProblem.IsRigid.exists_isAffineHom_representableBy`).
* **Geometry.** The representing scheme of an étale moduli problem over `Ell/B` is smooth of
  relative dimension one over `B`
  (`ModuliProblem.RelRepData.smoothOfRelativeDimension_one_structureMap`). It is surjective over `B`
  because every field has an elliptic curve and the problem is surjective over `Ell/B`
  (`ModuliProblem.RelRepData.surjective_structureMap`).

For `N = 3` and `B` with a point at which `3` is invertible, the problem is not rigid
(`ModuliProblem.not_isRigid_multiplicativeLevel_three`), so there is no fine moduli scheme.

## Main definitions

* `TauCeti.AlgebraicGeometry.EllObj.yMu hN h4`: the scheme `Y_μ(N)` over `B` with its universal
  elliptic curve.
* `TauCeti.AlgebraicGeometry.ModuliProblem.multiplicativeLevelRepresentableByYMu`: it represents
  the multiplicative level problem.
* `TauCeti.AlgebraicGeometry.EllObj.yMuImmersion`: the universal immersion `μ_N ↪ E_μ[N]`.
* `TauCeti.AlgebraicGeometry.EllObj.yMuIsoPullback`: the formation of `Y_μ(N)` commutes with base
  change in `B`.
* `TauCeti.AlgebraicGeometry.EllObj.yMuIsoYOne`: the isomorphism with `Y₁(N)` over a base with a
  primitive section of `μ_N`.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.exists_representableBy_multiplicativeLevel`: the
  multiplicative level problem is represented by an object affine and smooth of relative dimension
  one over `B`.
* `TauCeti.AlgebraicGeometry.EllObj.surjective_yMu_structureMap`: `Y_μ(N)` is surjective over `B`.
* `TauCeti.AlgebraicGeometry.EllObj.existsUnique_muHomPullback_yMuImmersion_eq`: the universal
  property of the universal immersion.
* `TauCeti.AlgebraicGeometry.EllObj.muHomPullback_yMuIsoPullback_hom_comp`: the universal immersion
  commutes with base change in `B`.
* `TauCeti.AlgebraicGeometry.EllObj.comp_yMuImmersion`: the universal immersion carries `ζ` to the
  universal point `(0, 0)` of the Tate normal form.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, Theorem 4.7.0.
* M. Fütterer, *Motivic p-adic L-functions for families of modular forms*, doctoral thesis,
  Heidelberg, 2018, Chapter II §3.4, pp. 95–96: the multiplicative marking `μ_N ↪ E[N]`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

open GroupScheme (mu muSectionPullback IsPrimitiveSection)

variable {B : Scheme.{u}} {N : ℕ} [NeZero N]

namespace ModuliProblem

/-- **The multiplicative level problem is representable for `N ≥ 4`** where `N` is invertible, by an
elliptic curve over a scheme which is affine and smooth of relative dimension one over `B`. The base
`B` need not contain a primitive `N`-th root of unity. -/
theorem exists_representableBy_multiplicativeLevel
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ N) :
    ∃ U : EllObj B, Nonempty ((multiplicativeLevel B N).RepresentableBy U) ∧
      IsAffineHom U.structureMap ∧ SmoothOfRelativeDimension 1 U.structureMap := by
  let D := multiplicativeLevelRelRepData hN
  have hD : D.HasProperty @IsAffineHom := D.hasProperty_iff.mpr fun X ↦
    have := D.hasProperty_iff.mp (hasProperty_isFinite_multiplicativeLevel hN D) X
    inferInstance
  obtain ⟨U, hU, ⟨R⟩⟩ :=
    (isRigid_multiplicativeLevel hN h4).exists_isAffineHom_representableBy D hD
  exact ⟨U, ⟨R⟩, hU, D.smoothOfRelativeDimension_one_structureMap
    (hasProperty_etale_multiplicativeLevel hN D) R⟩

end ModuliProblem

/-! ### The fine moduli scheme `Y_μ(N)` -/

namespace EllObj

variable (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ N)

/-- **The fine moduli scheme `Y_μ(N)`** over `B`, for `N ≥ 4` invertible on `B`, with its universal
elliptic curve: an object of `Ell/B` representing the problem of closed immersions of group schemes
`μ_N ↪ E[N]` (`ModuliProblem.multiplicativeLevelRepresentableByYMu`). It is chosen among the
representing objects, which are canonically isomorphic, so it should only be used through its
universal property. -/
noncomputable def yMu : EllObj B :=
  (ModuliProblem.exists_representableBy_multiplicativeLevel hN h4).choose

/-- `Y_μ(N)` is affine over `B`. -/
instance isAffineHom_yMu_structureMap : IsAffineHom (yMu hN h4).structureMap :=
  (ModuliProblem.exists_representableBy_multiplicativeLevel hN h4).choose_spec.2.1

/-- `Y_μ(N)` is smooth of relative dimension one over `B`. -/
instance smoothOfRelativeDimension_one_yMu_structureMap :
    SmoothOfRelativeDimension 1 (yMu hN h4).structureMap :=
  (ModuliProblem.exists_representableBy_multiplicativeLevel hN h4).choose_spec.2.2

/-- `Y_μ(N)` is surjective over `B`: over every field in which `N` is invertible there is an
elliptic curve, and it has a multiplicative level structure over an extension of the field. -/
instance surjective_yMu_structureMap : Surjective (yMu hN h4).structureMap :=
  (ModuliProblem.multiplicativeLevelRelRepData hN).surjective_structureMap
    (ModuliProblem.hasProperty_surjective_multiplicativeLevel hN _)
    (ModuliProblem.exists_representableBy_multiplicativeLevel hN h4).choose_spec.1.some

/-- `Y_μ(N)` is an affine scheme when `B` is, for example for `B = Spec ℤ[1/N]`. -/
instance isAffine_yMu_base [IsAffine B] : IsAffine (yMu hN h4).base :=
  isAffine_of_isAffineHom (yMu hN h4).structureMap

end EllObj

namespace ModuliProblem

/-- **`Y_μ(N)` represents the multiplicative level problem**: arrows `X ⟶ Y_μ(N)` of `Ell/B`
correspond to the multiplicative level structures of level `N` on `X`. -/
noncomputable def multiplicativeLevelRepresentableByYMu
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ N) :
    (multiplicativeLevel B N).RepresentableBy (EllObj.yMu hN h4) :=
  (exists_representableBy_multiplicativeLevel hN h4).choose_spec.1.some

end ModuliProblem

namespace EllObj

open ModuliProblem EllipticCurveGeom

section Immersion

variable (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ N)

/-- **The universal immersion** `μ_N ↪ E_μ[N]`, for the universal elliptic curve `E_μ` over
`Y_μ(N)`. It is a homomorphism of group schemes (`isMonHom_yMuImmersion`) and a closed immersion
(`isClosedImmersion_yMuImmersion_left`), and every multiplicative level structure is its base change
along a unique arrow (`existsUnique_muHomPullback_yMuImmersion_eq`). -/
noncomputable def yMuImmersion :
    (mu (yMu hN h4).base N).X ⟶ ((yMu hN h4).curve.torsion N).X :=
  (multiplicativeLevelEquiv _ ((multiplicativeLevelRepresentableByYMu hN h4).homEquiv (𝟙 _))).val

/-- The universal immersion is a homomorphism of group schemes. -/
instance isMonHom_yMuImmersion : IsMonHom (yMuImmersion hN h4) :=
  (multiplicativeLevelEquiv _ _).property.1

/-- The universal immersion is a closed immersion. -/
instance isClosedImmersion_yMuImmersion_left : IsClosedImmersion (yMuImmersion hN h4).left :=
  (multiplicativeLevelEquiv _ _).property.2

/-- The multiplicative level structure classified by an arrow `k` to `Y_μ(N)` is the base change
along `k` of the universal immersion. -/
@[simp]
theorem multiplicativeLevelEquiv_multiplicativeLevelRepresentableByYMu_homEquiv {X : EllObj B}
    (k : X ⟶ yMu hN h4) :
    (multiplicativeLevelEquiv X
        ((multiplicativeLevelRepresentableByYMu hN h4).homEquiv k)).val =
      muHomPullback N k.isPullback k.zero_total (yMuImmersion hN h4) := by
  rw [Functor.RepresentableBy.homEquiv_eq, multiplicativeLevelEquiv_map, yMuImmersion]

/-- **The universal property of `Y_μ(N)`.** A closed immersion of group schemes `α : μ_N ↪ E[N]`,
for an elliptic curve `E` over a `B`-scheme, is the base change of the universal immersion along
exactly one arrow of `Ell/B` to `Y_μ(N)`. -/
theorem existsUnique_muHomPullback_yMuImmersion_eq (X : EllObj B)
    (α : (mu X.base N).X ⟶ (X.curve.torsion N).X) [IsMonHom α] [IsClosedImmersion α.left] :
    ∃! k : X ⟶ yMu hN h4,
      muHomPullback N k.isPullback k.zero_total (yMuImmersion hN h4) = α := by
  let R := multiplicativeLevelRepresentableByYMu hN h4
  refine (existsUnique_congr fun k ↦ ?_).mpr
    (R.homEquiv.bijective.existsUnique ((multiplicativeLevelEquiv X).symm ⟨α, ‹_›, ‹_›⟩))
  rw [Equiv.eq_symm_apply, ← Subtype.val_inj,
    multiplicativeLevelEquiv_multiplicativeLevelRepresentableByYMu_homEquiv]

end Immersion

/-! ### Base change -/

section BaseChange

variable {B' : Scheme.{u}} (p : B' ⟶ B) (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ N)

/-- **`Y_μ(N)` commutes with base change**: for `p : B' ⟶ B`, the scheme `Y_μ(N)` over `B'` with its
universal curve is the base change along `p` of the one over `B`. -/
noncomputable def yMuIsoPullback :
    yMu (fun b ↦ p.natCast_residueField_ne_zero_iff.mpr (hN (p b))) h4 ≅ (yMu hN h4).pullback p :=
  (multiplicativeLevelRepresentableByYMu _ h4).uniqueUpToIso
    ((restrictRepresentableBy p (multiplicativeLevelRepresentableByYMu hN h4)).ofIso
      (multiplicativeLevelRestrictIso p))

/-- The arrow from `Y_μ(N)` over `B'` to `Y_μ(N)` over `B` given by `yMuIsoPullback` classifies the
universal multiplicative level structure over `B'`, regarded as a structure in `Ell/B`. -/
theorem homEquiv_yMuIsoPullback_hom_comp :
    (multiplicativeLevelRepresentableByYMu hN h4).homEquiv
        ((map p).map (yMuIsoPullback p hN h4).hom ≫ (yMu hN h4).pullbackHom p) =
      (multiplicativeLevelRestrictIso p).inv.app _
        ((multiplicativeLevelRepresentableByYMu _ h4).homEquiv (𝟙 _)) := by
  rw [homEquiv_map_comp_pullbackHom p _ (multiplicativeLevelRestrictIso p), yMuIsoPullback,
    Functor.RepresentableBy.homEquiv_uniqueUpToIso_hom]

/-- **The universal immersion commutes with base change**: the universal immersion over `B'` is the
base change of the one over `B` along the arrow given by `yMuIsoPullback`. -/
theorem muHomPullback_yMuIsoPullback_hom_comp :
    muHomPullback N
        ((map p).map (yMuIsoPullback p hN h4).hom ≫ (yMu hN h4).pullbackHom p).isPullback
        ((map p).map (yMuIsoPullback p hN h4).hom ≫ (yMu hN h4).pullbackHom p).zero_total
        (yMuImmersion hN h4) =
      yMuImmersion (fun b ↦ p.natCast_residueField_ne_zero_iff.mpr (hN (p b))) h4 := by
  rw [← multiplicativeLevelEquiv_multiplicativeLevelRepresentableByYMu_homEquiv,
    homEquiv_yMuIsoPullback_hom_comp]
  exact congrArg Subtype.val (multiplicativeLevelEquiv_multiplicativeLevelRestrictIso_inv_app p _ _)

end BaseChange

/-! ### Comparison with `Y₁(N)` -/

section PrimitiveRoot

variable {ζ : 𝟙_ (Over B) ⟶ (mu B N).X} (hζ : IsPrimitiveSection ζ) (h4 : 4 ≤ N)

/-- **`Y_μ(N)` is isomorphic to `Y₁(N)` over a base with a primitive root of unity**, through
`(E, α) ↦ (E, α(ζ))`. The isomorphism depends on the primitive section `ζ` of `μ_N`. -/
noncomputable def yMuIsoYOne : yMu hζ.natCast_residueField_ne_zero h4 ≅ yOne B N :=
  (multiplicativeLevelRepresentableByYMu _ h4).uniqueUpToIso
    (multiplicativeLevelRepresentableBy hζ h4)

/-- The universal immersion `μ_N ↪ E_μ[N]` carries `ζ` to the pull-back along `yMuIsoYOne` of the
point `(0, 0)` of the universal Tate normal form. -/
theorem comp_yMuImmersion :
    muSectionPullback N (yMu hζ.natCast_residueField_ne_zero h4).structureMap ζ ≫
        yMuImmersion hζ.natCast_residueField_ne_zero h4 ≫
          (yMu hζ.natCast_residueField_ne_zero h4).curve.torsionι N =
      pointsPullback ((yMuIsoYOne hζ h4).hom ≫ yOneι B N).isPullback
        ((yMuIsoYOne hζ h4).hom ≫ yOneι B N).zero_total (universalTatePoint B) := by
  rw [← comp_multiplicativeLevelRepresentableBy_homEquiv hζ h4, yMuIsoYOne,
    Functor.RepresentableBy.homEquiv_uniqueUpToIso_hom, yMuImmersion]

end PrimitiveRoot

end EllObj

end TauCeti.AlgebraicGeometry
