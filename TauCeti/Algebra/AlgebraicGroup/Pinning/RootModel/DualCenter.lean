/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.RootModel.Center
public import TauCeti.Algebra.AlgebraicGroup.Pinning.RootModel.PinnedAction
public import TauCeti.GroupTheory.CoinvariantsKer
public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.LinearAlgebra.RootSystem.HodgeInvariants
import TauCeti.LinearAlgebra.RootSystem.DualAction.Based

/-!
# The centre of the dual group

Let `P` be the based root datum of a reductive group `G`, with cocharacter lattice `Y`, and let a
group `W`, such as a Galois group or a Weil group, act on it by based automorphisms. The algebraic
fundamental group of `G` is `π₁ = Y ⧸ ℤΦ^∨`, with the action of `W` given by
`RootPairing.fundamentalGroupRepresentation`. Its group of coinvariants `(π₁)_W` is the target of
`RootPairing.hodgeSharp`, the projection from `Y`. Let `G' = Spec H` be a pinned group over a field
`k` with root datum `P.flip`, and lift the dual action of `W` to `G'` through automorphisms that
preserve the pinning. If the maximal torus of `G'` contains the centre, this file identifies
`Z(G')(A)` with `Hom(π₁, Aˣ)` for every `k`-algebra `A`, compatibly with the actions of `W`. So the
points of `Z(G')(A)` fixed by `W` are then the homomorphisms `π₁ → Aˣ` that factor through the
coinvariants of `W` on `π₁`.

The identification of `Z(G')(A)` is the case of the root datum `P.flip` of
`TauCeti.SplitMaximalTorus.RootModel.centerPointsMulEquiv`, because the root lattice of `P.flip` is
the coroot lattice of `P` (`RootPairing.rootSpan_flip`). A homomorphism `χ : π₁ → Aˣ` gives the
point of the dual torus that takes the value `χ [y]` at the character `y : Y`.

The homomorphism from `Hom((π₁)_W, Aˣ)` to `G'(A)` and the formula for the action of `W` on the
points given by homomorphisms `π₁ → Aˣ` are stated over any base ring with connected spectrum. The
results on central points are stated over a field. In characteristic zero the maximal torus of `G'`
contains the centre by `TauCeti.SplitMaximalTorus.definingIdeal_le_of_isCentral`.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.dualCenterPointsMulEquiv`: the points of `Z(G')(A)` are the
  homomorphisms `π₁ → Aˣ`.
* `TauCeti.SplitMaximalTorus.RootModel.coinvariantsPoints`: the homomorphism from
  `Hom((π₁)_W, Aˣ)` to `G'(A)`.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.coinvariantsPointsMulEquiv`: the points of
  `Z(G')(A)` fixed by `W` are the homomorphisms `(π₁)_W → Aˣ`.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.pointsAction_torusPoints_comp_mkQ`: the action
  of `W` on the points of the dual torus given by homomorphisms `π₁ → Aˣ` is dual to its action on
  `π₁`.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.pointsAction_dualCenterPointsMulEquiv`: the
  identification of `Z(G')(A)` with `Hom(π₁, Aˣ)` is compatible with the actions of `W`.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.range_coinvariantsPoints`: the image of
  `coinvariantsPoints` is the group of central `A`-points fixed by `W`.

## References

* R. E. Kottwitz, *Stable trace formula: cuspidal tempered terms*, Duke Math. J. 51 (1984), §1.
* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998), §1.
-/

public section

noncomputable section

open WithConv TauCeti.CommHopfAlgCat

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {k : Type u}
  {P : RootDatum ι X Y} {b : P.Base} {r : ℕ}

section Coinvariants

variable [CommRing k] [ConnectedSpace (PrimeSpectrum k)] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Module.Projective k (Bialgebra.CotangentSpace k H)]
  {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} (N : T.RootModel B b.flip)
  {W : Type*} [Monoid W] (μ : W →* P.Aut)

/-- The homomorphism from `Hom((π₁)_W, Aˣ)` to the points of the dual group over `A`, where `(π₁)_W`
is the group of coinvariants of an action of `W` on `π₁ = Y ⧸ ℤΦ^∨` that comes from an action `μ` on
the root datum. A homomorphism `χ` goes to the point of the dual torus that takes the value of `χ`
at the class of `y` on each character `y : Y`. -/
def coinvariantsPoints (A : Type*) [CommRing A] [Algebra k A] :
    (Multiplicative (Representation.Coinvariants (P.fundamentalGroupRepresentation μ)) →* Aˣ) →*
      WithConv (H →ₐ[k] A) :=
  N.torusPoints.comp <| MonoidHom.compHom'
    (P.hodgeSharp μ).toAddMonoidHom.toMultiplicative

/-- The point attached to a homomorphism on the coinvariants is the point of the dual torus given by
its composite with the projection `RootPairing.hodgeSharp` from `Y` to `(π₁)_W`. -/
@[simp]
theorem coinvariantsPoints_apply {A : Type*} [CommRing A] [Algebra k A]
    (χ : Multiplicative (Representation.Coinvariants (P.fundamentalGroupRepresentation μ)) →* Aˣ) :
    N.coinvariantsPoints μ A χ =
      N.torusPoints (χ.comp (P.hodgeSharp μ).toAddMonoidHom.toMultiplicative) :=
  (rfl)

/-- Distinct homomorphisms on the coinvariants give distinct points of the dual group. -/
theorem coinvariantsPoints_injective (A : Type*) [CommRing A] [Algebra k A] :
    Function.Injective (N.coinvariantsPoints μ A) := fun χ ψ h ↦ by
  -- Writing groups multiplicatively does not change the underlying map.
  have hs : Function.Surjective (P.hodgeSharp μ).toAddMonoidHom.toMultiplicative :=
    P.hodgeSharp_surjective μ
  rwa [coinvariantsPoints_apply, coinvariantsPoints_apply, N.torusPoints_injective.eq_iff,
    MonoidHom.cancel_right hs] at h

/-- The points attached to homomorphisms on the coinvariants are natural in the `k`-algebra. -/
theorem mapValue_coinvariantsPoints {A A' : Type*} [CommRing A] [Algebra k A] [CommRing A']
    [Algebra k A'] (f : A →ₐ[k] A') (χ : Multiplicative (Representation.Coinvariants
      (P.fundamentalGroupRepresentation μ)) →* Aˣ) :
    f.mapValue (N.coinvariantsPoints μ A χ) =
      N.coinvariantsPoints μ A' ((Units.map f.toMonoidHom).comp χ) := by
  rw [coinvariantsPoints_apply, coinvariantsPoints_apply, N.mapValue_torusPoints,
    MonoidHom.comp_assoc]

end Coinvariants

section Center

variable [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
  (N : T.RootModel B b.flip)

/-- The point of the dual torus given by a homomorphism `π₁ → Aˣ`, where `π₁ = Y ⧸ ℤΦ^∨`, is
central in the dual group. -/
theorem isCentralPoint_torusPoints_comp_mkQ_corootSpan {A : Type*} [CommRing A] [Algebra k A]
    (χ : Multiplicative (Y ⧸ P.corootSpan ℤ) →* Aˣ) : HopfAlgebra.IsCentralPoint
      (N.torusPoints (χ.comp (P.corootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative)) :=
  -- The root lattice of `P.flip` is the coroot lattice of `P` by definition, see
  -- `RootPairing.rootSpan_flip`.
  N.isCentralPoint_torusPoints_comp_mkQ χ

variable (hZ : T.definingIdeal ≤ CommHopfAlgCat.centerDefiningIdeal H)
include N hZ

/-- **The points of the centre of the dual group.** If the maximal torus of the dual group contains
the centre, the central `A`-points of the dual group are the homomorphisms `π₁ → Aˣ`, where
`π₁ = Y ⧸ ℤΦ^∨` is the algebraic fundamental group. This is `centerPointsMulEquiv` for the root
datum `P.flip`. It is natural in `A` by `mapValue_dualCenterPointsMulEquiv`. -/
def dualCenterPointsMulEquiv (A : Type*) [CommRing A] [Algebra k A] :
    (Multiplicative (Y ⧸ P.corootSpan ℤ) →* Aˣ) ≃* HopfAlgebra.center k H A :=
  -- The root lattice of `P.flip` is the coroot lattice of `P` by definition, see
  -- `RootPairing.rootSpan_flip`.
  N.centerPointsMulEquiv hZ A

/-- The central point attached to `χ : π₁ → Aˣ` is the point of the dual torus given by `χ` on the
classes of characters `y : Y`. -/
@[simp]
theorem coe_dualCenterPointsMulEquiv_apply {A : Type*} [CommRing A] [Algebra k A]
    (χ : Multiplicative (Y ⧸ P.corootSpan ℤ) →* Aˣ) :
    (N.dualCenterPointsMulEquiv hZ A χ : WithConv (H →ₐ[k] A)) =
      N.torusPoints (χ.comp (P.corootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative) :=
  -- By definition this is the statement for the root datum `P.flip`.
  N.coe_centerPointsMulEquiv_apply hZ χ

/-- A central point of the dual group is the point of the dual torus given by the homomorphism
`π₁ → Aˣ` attached to it. -/
@[simp]
theorem torusPoints_dualCenterPointsMulEquiv_symm {A : Type*} [CommRing A] [Algebra k A]
    (g : HopfAlgebra.center k H A) :
    N.torusPoints (((N.dualCenterPointsMulEquiv hZ A).symm g).comp
      (P.corootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative) = g := by
  rw [← N.coe_dualCenterPointsMulEquiv_apply hZ, MulEquiv.apply_symm_apply]

/-- The parametrization of the central points of the dual group is natural in the `k`-algebra. -/
theorem mapValue_dualCenterPointsMulEquiv {A A' : Type*} [CommRing A] [Algebra k A] [CommRing A']
    [Algebra k A'] (f : A →ₐ[k] A') (χ : Multiplicative (Y ⧸ P.corootSpan ℤ) →* Aˣ) :
    f.mapValue (N.dualCenterPointsMulEquiv hZ A χ : WithConv (H →ₐ[k] A)) =
      N.dualCenterPointsMulEquiv hZ A' ((Units.map f.toMonoidHom).comp χ) := by
  rw [coe_dualCenterPointsMulEquiv_apply, coe_dualCenterPointsMulEquiv_apply,
    N.mapValue_torusPoints, MonoidHom.comp_assoc]

end Center

section PinnedAction

variable [CommRing k] [ConnectedSpace (PrimeSpectrum k)] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {p : Pinning k H r}
  {N : p.torus.RootModel p.borel b.flip}
  {W : Type*} [Group W] {a : W →* b.basedAut} (L : N.PinnedAction (b.dualGaloisAction a))
include L

/-- **The action on the points given by `π₁` is dual to the action on `π₁`.** For `χ : π₁ → Aˣ`, an
element `w` maps the point of the dual torus given by `χ` to the point given by `χ ∘ w⁻¹`, where `w`
acts on `π₁ = Y ⧸ ℤΦ^∨` through its action on cocharacters. Over a field these points are central
(`isCentralPoint_torusPoints_comp_mkQ_corootSpan`), and they are all central points if the torus
contains the centre (`dualCenterPointsMulEquiv`). -/
theorem PinnedAction.pointsAction_torusPoints_comp_mkQ
    {A : Type*} [CommRing A] [Algebra k A] (w : W)
    (χ : Multiplicative (Y ⧸ P.corootSpan ℤ) →* Aˣ) :
    pointsAction L.coordinate A w
        (N.torusPoints (χ.comp (P.corootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative)) =
      N.torusPoints (((P.fundamentalGroupRepresentation
        (b.basedAut.subtype.comp a)).toMulAut.dualAction Aˣ w χ).comp
          (P.corootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative) := by
  rw [L.pointsAction_torusPoints]
  refine congrArg N.torusPoints (MonoidHom.ext fun y ↦ ?_)
  have h : P.flip.weightRepresentation b.flip.basedAut.subtype (b.dualGaloisAction a w)⁻¹
      y.toAdd = P.dualGaloisRepresentation (b.basedAut.subtype.comp a) w⁻¹ y.toAdd := by
    rw [← RootPairing.weightRepresentation_dualGaloisAction, ← b.subtype_comp_dualGaloisAction,
      ← map_inv, RootPairing.weightRepresentation_apply, RootPairing.weightRepresentation_apply,
      MonoidHom.comp_apply]
  simp only [MonoidHom.dualAction_apply, Representation.toMulAut_symm_apply, MonoidHom.comp_apply,
    h]
  refine congrArg χ (congrArg Multiplicative.ofAdd ?_)
  -- The projection `mkQ` sends `y` to its class.
  exact (P.fundamentalGroupRepresentation_mk _ w⁻¹ y.toAdd).symm

/-- The point of `G'(A)` given by `χ : π₁ → Aˣ` is fixed by `W` exactly when `χ` is trivial on the
kernel of the projection of `π₁` to its coinvariants. -/
theorem PinnedAction.forall_pointsAction_torusPoints_comp_mkQ_eq_iff
    {A : Type*} [CommRing A] [Algebra k A] (χ : Multiplicative (Y ⧸ P.corootSpan ℤ) →* Aˣ) :
    (∀ w, pointsAction L.coordinate A w
        (N.torusPoints (χ.comp (P.corootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative)) =
      N.torusPoints (χ.comp (P.corootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative)) ↔
      (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a)).toMulAut.coinvariantsKer ≤
        χ.ker := by
  -- Writing groups multiplicatively does not change the underlying map.
  have hmk : Function.Surjective (P.corootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative :=
    (P.corootSpan ℤ).mkQ_surjective
  simp only [L.pointsAction_torusPoints_comp_mkQ, N.torusPoints_injective.eq_iff,
    MonoidHom.cancel_right hmk, MonoidHom.forall_dualAction_eq_iff]

end PinnedAction

variable [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.Smooth k H]
  {p : Pinning k H r} {N : p.torus.RootModel p.borel b.flip}
  {W : Type*} [Group W] {a : W →* b.basedAut} (L : N.PinnedAction (b.dualGaloisAction a))
  (hZ : p.torus.definingIdeal ≤ CommHopfAlgCat.centerDefiningIdeal H)
include L

/-- **The centre of the dual group is `Hom(π₁, 𝔾ₘ)` compatibly with the actions of `W`**, on points:
if the maximal torus of `G'` contains the centre, then an element `w` maps the central point
attached to `χ : π₁ → Aˣ` to the one attached to `χ ∘ w⁻¹`. -/
theorem PinnedAction.pointsAction_dualCenterPointsMulEquiv [ConnectedSpace (PrimeSpectrum H)]
    {A : Type*} [CommRing A] [Algebra k A] (w : W)
    (χ : Multiplicative (Y ⧸ P.corootSpan ℤ) →* Aˣ) :
    pointsAction L.coordinate A w (N.dualCenterPointsMulEquiv hZ A χ) =
      N.dualCenterPointsMulEquiv hZ A ((P.fundamentalGroupRepresentation
        (b.basedAut.subtype.comp a)).toMulAut.dualAction Aˣ w χ) := by
  rw [coe_dualCenterPointsMulEquiv_apply, coe_dualCenterPointsMulEquiv_apply,
    L.pointsAction_torusPoints_comp_mkQ]

include hZ

/-- **The fixed points of the centre of the dual group.** If the maximal torus of `G'` contains
the centre, then for every `k`-algebra `A` the central `A`-points of `G'` fixed by `W` are the
points of the dual torus given by homomorphisms `(π₁)_W → Aˣ`. -/
theorem PinnedAction.range_coinvariantsPoints (A : Type*) [CommRing A] [Algebra k A] :
    (N.coinvariantsPoints (b.basedAut.subtype.comp a) A).range = HopfAlgebra.center k H A ⊓
      ⨅ w, fixedSubgroup (pointsAction L.coordinate A w : _ →* _) := by
  have := p.reductive.reductiveCommHopfAlgProperty.geometricallyConnected.connectedSpace
  ext g
  simp only [Subgroup.mem_inf, Subgroup.mem_iInf, mem_fixedSubgroup, MonoidHom.coe_ofClass]
  constructor
  · rintro ⟨χ, rfl⟩
    -- The projection `Y → (π₁)_W` factors through `π₁`.
    have h : χ.comp (P.hodgeSharp (b.basedAut.subtype.comp a)).toAddMonoidHom.toMultiplicative =
        (χ.comp (Representation.Coinvariants.mk (P.fundamentalGroupRepresentation
          (b.basedAut.subtype.comp a))).toAddMonoidHom.toMultiplicative).comp
          (P.corootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative := by
      ext y
      simp [RootPairing.hodgeSharp_apply]
    rw [coinvariantsPoints_apply, h, L.forall_pointsAction_torusPoints_comp_mkQ_eq_iff,
      MonoidHom.coinvariantsKer_le_ker_iff]
    exact ⟨HopfAlgebra.mem_center.mpr (N.isCentralPoint_torusPoints_comp_mkQ_corootSpan _),
      fun w x ↦ by simp [-RootPairing.fundamentalGroupRepresentation_comp]⟩
  · rintro ⟨hg, hfix⟩
    obtain ⟨χ, rfl⟩ : ∃ χ : Multiplicative (Y ⧸ P.corootSpan ℤ) →* Aˣ, N.torusPoints
        (χ.comp (P.corootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative) = g :=
      ⟨_, N.torusPoints_dualCenterPointsMulEquiv_symm hZ ⟨g, hg⟩⟩
    rw [L.forall_pointsAction_torusPoints_comp_mkQ_eq_iff,
      MonoidHom.coinvariantsKer_le_ker_iff] at hfix
    let ψ := Representation.Coinvariants.lift
      (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a))
      χ.toAdditiveRight.toIntLinearMap fun w ↦ LinearMap.ext fun x ↦ by
        simpa using congrArg Additive.ofMul (hfix w (.ofAdd x))
    refine ⟨ψ.toAddMonoidHom.toMultiplicativeLeft, ?_⟩
    rw [coinvariantsPoints_apply]
    congr 1
    ext y
    simp [ψ, RootPairing.hodgeSharp_apply]

/-- **The fixed points of the centre of the dual group**, as an isomorphism: if the maximal
torus of `G'` contains the centre, then for every `k`-algebra `A` the group `Z(G')(A)^W` is
isomorphic to `Hom((π₁)_W, Aˣ)`, where `(π₁)_W` is the group of coinvariants of `W` on
`π₁ = Y ⧸ ℤΦ^∨`. It is natural in `A` by `mapValue_coinvariantsPoints`. -/
def PinnedAction.coinvariantsPointsMulEquiv (A : Type*) [CommRing A] [Algebra k A] :
    (Multiplicative (Representation.Coinvariants
      (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a))) →* Aˣ) ≃*
      ↥(HopfAlgebra.center k H A ⊓
        ⨅ w, fixedSubgroup (pointsAction L.coordinate A w : _ →* _)) :=
  (MonoidHom.ofInjective (N.coinvariantsPoints_injective (b.basedAut.subtype.comp a) A)).trans
    (MulEquiv.subgroupCongr (L.range_coinvariantsPoints hZ A))

/-- The fixed central point attached to `χ : (π₁)_W → Aˣ` is the point `coinvariantsPoints` of the
dual torus. -/
@[simp]
theorem PinnedAction.coe_coinvariantsPointsMulEquiv_apply {A : Type*} [CommRing A] [Algebra k A]
    (χ : Multiplicative (Representation.Coinvariants
      (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a))) →* Aˣ) :
    (L.coinvariantsPointsMulEquiv hZ A χ : WithConv (H →ₐ[k] A)) =
      N.coinvariantsPoints (b.basedAut.subtype.comp a) A χ := by
  rw [coinvariantsPointsMulEquiv, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    MonoidHom.ofInjective_apply]

/-- A fixed central point is the point `coinvariantsPoints` of the homomorphism `(π₁)_W → Aˣ`
attached to it. -/
@[simp]
theorem PinnedAction.coinvariantsPoints_coinvariantsPointsMulEquiv_symm {A : Type*} [CommRing A]
    [Algebra k A] (g : ↥(HopfAlgebra.center k H A ⊓ ⨅ w, fixedSubgroup
      (pointsAction L.coordinate A w : WithConv (H →ₐ[k] A) →* WithConv (H →ₐ[k] A)))) :
    N.coinvariantsPoints (b.basedAut.subtype.comp a) A
      ((L.coinvariantsPointsMulEquiv hZ A).symm g) = g := by
  rw [← L.coe_coinvariantsPointsMulEquiv_apply hZ, MulEquiv.apply_symm_apply]

end TauCeti.SplitMaximalTorus.RootModel
