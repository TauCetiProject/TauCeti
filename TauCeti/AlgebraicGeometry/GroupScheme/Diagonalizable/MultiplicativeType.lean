/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Product
public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Smooth
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Descent.Fppf
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Morphisms.Affine.TargetLocal
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.Monoidal.Mon

/-!
# Groups of multiplicative type and tori over a base

Let `S` be a scheme. A group scheme `G` over `S` is *diagonalizable* when it is isomorphic to
`D_S(M)` for a finitely generated abelian group `M`, and a *split torus* when `M` can moreover be
chosen free, so that `G ≅ 𝔾_m^r`. It is *of multiplicative type* when it becomes diagonalizable
after base change to the members of an fppf cover of `S`, and a *torus* when it becomes a split
torus there. For instance `μ_n = D_S(ℤ/n)` is diagonalizable, hence of multiplicative type.
SGA 3 defines groups of multiplicative type with fpqc covers; for groups of finite type over the
base, the only ones considered here, both definitions agree, since such groups are already
diagonalizable étale-locally (SGA 3, Exp. X, 4.5).

The four predicates are invariant under isomorphism and stable under base change; for `D_S(M)`
this is `TauCeti.GroupScheme.diagonalizableBaseChangeIso`. They are also stable under products
`G ×_S H`, the product `G ⊗ H` in group schemes over `S`: for diagonalizable groups this is
`D_S(M) ×_S D_S(N) ≅ D_S(M × N)` (`TauCeti.GroupScheme.diagonalizableProdIso`), and fppf covers
splitting `G` and `H` have a common fppf refinement, over which base change carries `G ⊗ H` to the
product of the base changes. For instance `𝔾_m ×_S μ_n` is of multiplicative type.

Being of multiplicative type and being a torus are moreover fppf-local on the base: they hold
for `G` exactly when they hold for its base changes to the members of one fppf cover, since an
fppf cover of each member of an fppf cover gives an fppf cover of `S`. Being diagonalizable is
not fppf-local: over `S = Spec (k × k)`, the group which is `𝔾_m` over one point and `μ₂` over
the other is diagonalizable over each point but not over `S`.

The structure morphism of a group of multiplicative type is affine, flat and locally of finite
presentation, and that of a torus is smooth. Each property holds for `D_T(M)` over every base `T`,
is local on the target and descends along fppf coverings, so it descends from the members of an
fppf cover to `S` by `CategoryTheory.MorphismProperty.of_pullback_snd_of_fppfCover`. Like every
group scheme, a group of multiplicative type is also surjective over the base
(`TauCeti.GroupScheme.surjective_hom_of_monObj`), hence faithfully flat.

More precisely, a group of multiplicative type is smooth exactly when, on a cover splitting it as
`G_{Uᵢ} ≅ D_{Uᵢ}(Mᵢ)`, the order of the torsion of each `Mᵢ` is invertible on `Uᵢ`; this does not
depend on the splitting cover. Smoothness is fppf-local on the base, so this reduces to the
smoothness criterion `TauCeti.GroupScheme.smooth_diagonalizable_iff` for `D_{Uᵢ}(Mᵢ)`.

## Main declarations

* `TauCeti.GroupScheme.IsDiagonalizable`, `TauCeti.GroupScheme.IsSplitTorus`,
  `TauCeti.GroupScheme.IsMultiplicativeType` and `TauCeti.GroupScheme.IsTorus`: the four
  predicates on group schemes over `S`, unfolded by `TauCeti.GroupScheme.isDiagonalizable_iff`,
  `isSplitTorus_iff`, `isMultiplicativeType_iff` and `isTorus_iff`.
* `TauCeti.GroupScheme.IsMultiplicativeType.baseChange` and
  `TauCeti.GroupScheme.IsTorus.baseChange`: stability under base change.
* `TauCeti.GroupScheme.IsDiagonalizable.tensorObj`, `IsSplitTorus.tensorObj`,
  `IsMultiplicativeType.tensorObj` and `IsTorus.tensorObj`: stability under products over `S`.
* `TauCeti.GroupScheme.isMultiplicativeType_iff_of_cover` and
  `TauCeti.GroupScheme.isTorus_iff_of_cover`: both predicates are fppf-local on the base.
* `TauCeti.GroupScheme.IsMultiplicativeType.isAffineHom`, `IsMultiplicativeType.flat` and
  `IsMultiplicativeType.locallyOfFinitePresentation`: the structure morphism of a group of
  multiplicative type is affine, flat and locally of finite presentation.
* `TauCeti.GroupScheme.IsTorus.smooth`: a torus is smooth over the base.
* `TauCeti.GroupScheme.smooth_iff_forall_isInvertibleOn_of_cover`: a group split by an fppf cover
  as `G_{Uᵢ} ≅ D_{Uᵢ}(Mᵢ)` is smooth exactly when the order of the torsion of each `Mᵢ` is
  invertible on `Uᵢ`.
* `TauCeti.GroupScheme.IsDiagonalizable.isCommMonObj`: a diagonalizable group is commutative.

## References

* M. Demazure, A. Grothendieck et al., *Schémas en groupes* (SGA 3), Exp. IX, 1.1 (the
  definitions), 1.5 (base change and fpqc-locality) and 2.1 (affineness, flatness, finite
  presentation and smoothness).
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory

namespace TauCeti.GroupScheme

universe u

variable {S : Scheme.{u}}

/-- A group scheme `G` over `S` is *diagonalizable* if it is isomorphic to `D_S(M)` for some
finitely generated abelian group `M`. -/
def IsDiagonalizable (G : Grp (Over S)) : Prop :=
  ∃ (M : Type u) (_ : AddCommGroup M) (_ : AddGroup.FG M), Nonempty (G ≅ diagonalizable S M)

/-- A group scheme `G` over `S` is a *split torus* if it is isomorphic to `D_S(M)` for some
finitely generated free abelian group `M`. -/
def IsSplitTorus (G : Grp (Over S)) : Prop :=
  ∃ (M : Type u) (_ : AddCommGroup M) (_ : AddGroup.FG M), Module.Free ℤ M ∧
    Nonempty (G ≅ diagonalizable S M)

/-- A group scheme `G` over `S` is *of multiplicative type* if it becomes diagonalizable after
base change to the members of an fppf cover of `S`. -/
def IsMultiplicativeType (G : Grp (Over S)) : Prop :=
  ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S,
    ∀ i, IsDiagonalizable ((Over.pullback (𝒰.f i)).mapGrp.obj G)

/-- A group scheme `G` over `S` is a *torus* if it becomes a split torus after base change to the
members of an fppf cover of `S`. -/
def IsTorus (G : Grp (Over S)) : Prop :=
  ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S,
    ∀ i, IsSplitTorus ((Over.pullback (𝒰.f i)).mapGrp.obj G)

/-- Unfolding `IsDiagonalizable`: `G` is isomorphic to `D_S(M)` for some finitely generated
abelian group `M`. -/
theorem isDiagonalizable_iff {G : Grp (Over S)} :
    IsDiagonalizable G ↔
      ∃ (M : Type u) (_ : AddCommGroup M) (_ : AddGroup.FG M), Nonempty (G ≅ diagonalizable S M) :=
  Iff.rfl

/-- Unfolding `IsSplitTorus`: `G` is isomorphic to `D_S(M)` for some finitely generated free
abelian group `M`. -/
theorem isSplitTorus_iff {G : Grp (Over S)} :
    IsSplitTorus G ↔
      ∃ (M : Type u) (_ : AddCommGroup M) (_ : AddGroup.FG M), Module.Free ℤ M ∧
        Nonempty (G ≅ diagonalizable S M) :=
  Iff.rfl

/-- Unfolding `IsMultiplicativeType`: `G` becomes diagonalizable after base change to the members
of some fppf cover of `S`. -/
theorem isMultiplicativeType_iff {G : Grp (Over S)} :
    IsMultiplicativeType G ↔ ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S,
      ∀ i, IsDiagonalizable ((Over.pullback (𝒰.f i)).mapGrp.obj G) :=
  Iff.rfl

/-- Unfolding `IsTorus`: `G` becomes a split torus after base change to the members of some fppf
cover of `S`. -/
theorem isTorus_iff {G : Grp (Over S)} :
    IsTorus G ↔ ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S,
      ∀ i, IsSplitTorus ((Over.pullback (𝒰.f i)).mapGrp.obj G) :=
  Iff.rfl

section FppfLocal

/-! ### Predicates holding after base change to an fppf cover -/

variable (P : ∀ {T : Scheme.{u}}, Grp (Over T) → Prop)
  (hiso : ∀ {T : Scheme.{u}} {G H : Grp (Over T)}, (G ≅ H) → P G → P H)
  (hbc : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) {G : Grp (Over T)}, P G →
    P ((Over.pullback f).mapGrp.obj G))

include hbc in
/-- A predicate stable under base change holds after base change to the trivial cover. -/
private theorem exists_cover_of_mem {G : Grp (Over S)} (hG : P G) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S,
      ∀ i, P ((Over.pullback (𝒰.f i)).mapGrp.obj G) :=
  ⟨Scheme.Hom.cover (P := (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}))
    (𝟙 S) ⟨inferInstance, inferInstance⟩, fun _ ↦ hbc _ hG⟩

include hiso in
/-- Holding after base change to an fppf cover is invariant under isomorphism. -/
private theorem exists_cover_of_iso {G H : Grp (Over S)} (e : G ≅ H)
    (hG : ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S,
      ∀ i, P ((Over.pullback (𝒰.f i)).mapGrp.obj G)) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S,
      ∀ i, P ((Over.pullback (𝒰.f i)).mapGrp.obj H) :=
  let ⟨𝒰, h⟩ := hG
  ⟨𝒰, fun i ↦ hiso ((Over.pullback (𝒰.f i)).mapGrp.mapIso e) (h i)⟩

include hiso hbc in
/-- Holding after base change to an fppf cover is stable under base change: the cover pulls back
to an fppf cover. -/
private theorem exists_cover_baseChange {S' : Scheme.{u}} (f : S' ⟶ S) {G : Grp (Over S)}
    (hG : ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S,
      ∀ i, P ((Over.pullback (𝒰.f i)).mapGrp.obj G)) :
    ∃ 𝒱 : Scheme.Cover.{u} Scheme.fppfPrecoverage S',
      ∀ j, P ((Over.pullback (𝒱.f j)).mapGrp.obj ((Over.pullback f).mapGrp.obj G)) := by
  obtain ⟨𝒰, h⟩ := hG
  -- Over `S' ×_S Uᵢ`, base change along `f` and then the first projection is base change along
  -- `Uᵢ ⟶ S` and then the second projection.
  exact ⟨𝒰.pullback₁ f, fun i ↦ hiso
    ((Over.mapGrpPullbackCompOfEq (pullback.snd _ _) rfl).app G ≪≫
      ((Over.mapGrpPullbackCompOfEq (pullback.fst _ _) pullback.condition).app G).symm)
    (hbc (pullback.snd _ _) (h i))⟩

include hiso in
/-- A predicate holding after base change to an fppf cover of each member of an fppf cover holds
after base change to the composite fppf cover. -/
private theorem exists_cover_of_cover {G : Grp (Over S)}
    (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S)
    (h : ∀ i, ∃ 𝒱 : Scheme.Cover.{u} Scheme.fppfPrecoverage (𝒰.X i),
      ∀ j, P ((Over.pullback (𝒱.f j)).mapGrp.obj ((Over.pullback (𝒰.f i)).mapGrp.obj G))) :
    ∃ 𝒲 : Scheme.Cover.{u} Scheme.fppfPrecoverage S,
      ∀ k, P ((Over.pullback (𝒲.f k)).mapGrp.obj G) := by
  choose 𝒱 h𝒱 using h
  exact ⟨Precoverage.ZeroHypercover.bind (J := Scheme.fppfPrecoverage) 𝒰 𝒱, fun ⟨i, j⟩ ↦
    hiso ((Over.mapGrpPullbackComp ((𝒱 i).f j) (𝒰.f i)).app G).symm (h𝒱 i j)⟩

include hiso hbc in
/-- A predicate stable under products, holding for `G` and for `H` after base change to the members
of fppf covers, holds for `G ⊗ H` after base change to the members of a common refinement. -/
private theorem exists_cover_tensorObj
    (hprod : ∀ {T : Scheme.{u}} {G H : Grp (Over T)}, P G → P H → P (G ⊗ H))
    {G H : Grp (Over S)}
    (hG : ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S,
      ∀ i, P ((Over.pullback (𝒰.f i)).mapGrp.obj G))
    (hH : ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S,
      ∀ i, P ((Over.pullback (𝒰.f i)).mapGrp.obj H)) :
    ∃ 𝒲 : Scheme.Cover.{u} Scheme.fppfPrecoverage S,
      ∀ k, P ((Over.pullback (𝒲.f k)).mapGrp.obj (G ⊗ H)) := by
  obtain ⟨𝒰, hG⟩ := hG
  -- Over each member `Uᵢ` of a cover splitting `G`, pull back a cover splitting `H`; `G` stays
  -- split over its members, and base change carries `G ⊗ H` to the product of base changes.
  refine exists_cover_of_cover P hiso 𝒰 fun i ↦ ?_
  obtain ⟨𝒱, h𝒱⟩ := exists_cover_baseChange P hiso hbc (𝒰.f i) hH
  exact ⟨𝒱, fun j ↦ hiso
    (Functor.Monoidal.μIso (Over.pullback (𝒱.f j)).mapGrp _ _ ≪≫
      (Over.pullback (𝒱.f j)).mapGrp.mapIso
        (Functor.Monoidal.μIso (Over.pullback (𝒰.f i)).mapGrp G H))
    (hprod (hbc _ (hG i)) (h𝒱 j))⟩

end FppfLocal

/-! ### Diagonalizable groups and split tori -/

variable {G H : Grp (Over S)}

/-- `D_S(M)` is diagonalizable. -/
theorem isDiagonalizable_diagonalizable (M : Type u) [AddCommGroup M] [AddGroup.FG M] :
    IsDiagonalizable (diagonalizable S M) :=
  ⟨M, _, _, ⟨Iso.refl _⟩⟩

/-- For `M` free, `D_S(M)` is a split torus. -/
theorem isSplitTorus_diagonalizable (M : Type u) [AddCommGroup M] [AddGroup.FG M]
    [Module.Free ℤ M] : IsSplitTorus (diagonalizable S M) :=
  ⟨M, _, _, ‹_›, ⟨Iso.refl _⟩⟩

/-- Being diagonalizable is invariant under isomorphism. -/
theorem IsDiagonalizable.of_iso (hG : IsDiagonalizable G) (e : G ≅ H) : IsDiagonalizable H :=
  let ⟨M, _, _, ⟨e'⟩⟩ := hG
  ⟨M, _, _, ⟨e.symm ≪≫ e'⟩⟩

/-- Being a split torus is invariant under isomorphism. -/
theorem IsSplitTorus.of_iso (hG : IsSplitTorus G) (e : G ≅ H) : IsSplitTorus H :=
  let ⟨M, _, _, hM, ⟨e'⟩⟩ := hG
  ⟨M, _, _, hM, ⟨e.symm ≪≫ e'⟩⟩

/-- A split torus is diagonalizable. -/
theorem IsSplitTorus.isDiagonalizable (hG : IsSplitTorus G) : IsDiagonalizable G :=
  let ⟨M, _, _, _, e⟩ := hG
  ⟨M, _, _, e⟩

/-- The base change of a diagonalizable group is diagonalizable: the base change of `D_S(M)`
along `S' ⟶ S` is `D_{S'}(M)`. -/
theorem IsDiagonalizable.baseChange (hG : IsDiagonalizable G) {S' : Scheme.{u}} (f : S' ⟶ S) :
    IsDiagonalizable ((Over.pullback f).mapGrp.obj G) :=
  let ⟨M, _, _, ⟨e⟩⟩ := hG
  ⟨M, _, _, ⟨(Over.pullback f).mapGrp.mapIso e ≪≫ diagonalizableBaseChangeIso M f⟩⟩

/-- The base change of a split torus is a split torus. -/
theorem IsSplitTorus.baseChange (hG : IsSplitTorus G) {S' : Scheme.{u}} (f : S' ⟶ S) :
    IsSplitTorus ((Over.pullback f).mapGrp.obj G) :=
  let ⟨M, _, _, hM, ⟨e⟩⟩ := hG
  ⟨M, _, _, hM, ⟨(Over.pullback f).mapGrp.mapIso e ≪≫ diagonalizableBaseChangeIso M f⟩⟩

/-- **Diagonalizable groups are stable under products**: `D_S(M) ×_S D_S(N) ≅ D_S(M × N)`. -/
theorem IsDiagonalizable.tensorObj (hG : IsDiagonalizable G) (hH : IsDiagonalizable H) :
    IsDiagonalizable (G ⊗ H) :=
  let ⟨M, _, _, ⟨eG⟩⟩ := hG
  let ⟨N, _, _, ⟨eH⟩⟩ := hH
  ⟨M × N, _, _, ⟨(eG ⊗ᵢ eH) ≪≫ (diagonalizableProdIso S M N).symm⟩⟩

/-- **Split tori are stable under products**: `𝔾_m^r ×_S 𝔾_m^s ≅ 𝔾_m^{r + s}`. -/
theorem IsSplitTorus.tensorObj (hG : IsSplitTorus G) (hH : IsSplitTorus H) :
    IsSplitTorus (G ⊗ H) :=
  let ⟨M, _, _, _, ⟨eG⟩⟩ := hG
  let ⟨N, _, _, _, ⟨eH⟩⟩ := hH
  ⟨M × N, _, _, inferInstance, ⟨(eG ⊗ᵢ eH) ≪≫ (diagonalizableProdIso S M N).symm⟩⟩

/-- A diagonalizable group is commutative. -/
theorem IsDiagonalizable.isCommMonObj (hG : IsDiagonalizable G) : IsCommMonObj G.X :=
  let ⟨_, _, _, ⟨e⟩⟩ := hG
  isCommMonObj_of_grp_iso e.symm inferInstance

/-- A property of morphisms respecting isomorphisms, which holds for the structure morphism of
every `D_S(M)`, holds for the structure morphism of every diagonalizable group. -/
private theorem IsDiagonalizable.hom_mem {P : MorphismProperty Scheme.{u}} [P.RespectsIso]
    (hG : IsDiagonalizable G)
    (hP : ∀ (M : Type u) [AddCommGroup M] [AddGroup.FG M], P (diagonalizable S M).X.hom) :
    P G.X.hom :=
  let ⟨M, _, _, ⟨e⟩⟩ := hG
  (MorphismProperty.over_iso_iff P ((Grp.forget _).mapIso e)).mpr (hP M)

/-- A diagonalizable group is affine over the base. -/
theorem IsDiagonalizable.isAffineHom (hG : IsDiagonalizable G) : IsAffineHom G.X.hom :=
  have : MorphismProperty.RespectsIso @IsAffineHom.{u} :=
    isZariskiLocalAtTarget_isAffineHom.toRespects
  hG.hom_mem (P := @IsAffineHom) fun _ _ _ ↦ inferInstance

/-- A diagonalizable group is flat over the base. -/
theorem IsDiagonalizable.flat (hG : IsDiagonalizable G) : Flat G.X.hom :=
  hG.hom_mem (P := @Flat) fun _ _ _ ↦ inferInstance

/-- A diagonalizable group is locally of finite presentation over the base. -/
theorem IsDiagonalizable.locallyOfFinitePresentation (hG : IsDiagonalizable G) :
    LocallyOfFinitePresentation G.X.hom :=
  hG.hom_mem (P := @LocallyOfFinitePresentation) fun _ _ _ ↦ inferInstance

/-- A split torus is smooth over the base. -/
theorem IsSplitTorus.smooth (hG : IsSplitTorus G) : Smooth G.X.hom := by
  obtain ⟨M, _, _, _, ⟨e⟩⟩ := hG
  have := Module.isTorsionFree_int_iff_hasUniqueDiv.mp (inferInstance : Module.IsTorsionFree ℤ M)
  have : MorphismProperty.RespectsIso @Smooth.{u} :=
    (HasRingHomProperty.instIsZariskiLocalAtTarget @Smooth).toRespects
  exact (MorphismProperty.over_iso_iff @Smooth ((Grp.forget _).mapIso e)).mpr
    (smooth_diagonalizable (S := S) M)

/-! ### Groups of multiplicative type and tori -/

/-- A diagonalizable group is of multiplicative type, split by the trivial cover. -/
theorem IsDiagonalizable.isMultiplicativeType (hG : IsDiagonalizable G) :
    IsMultiplicativeType G :=
  exists_cover_of_mem (P := IsDiagonalizable) (fun f _ hG ↦ hG.baseChange f) hG

/-- A split torus is a torus, split by the trivial cover. -/
theorem IsSplitTorus.isTorus (hG : IsSplitTorus G) : IsTorus G :=
  exists_cover_of_mem (P := IsSplitTorus) (fun f _ hG ↦ hG.baseChange f) hG

/-- A torus is of multiplicative type. -/
theorem IsTorus.isMultiplicativeType (hG : IsTorus G) : IsMultiplicativeType G :=
  let ⟨𝒰, h⟩ := hG
  ⟨𝒰, fun i ↦ (h i).isDiagonalizable⟩

/-- `D_S(M)` is of multiplicative type. -/
theorem isMultiplicativeType_diagonalizable (M : Type u) [AddCommGroup M] [AddGroup.FG M] :
    IsMultiplicativeType (diagonalizable S M) :=
  (isDiagonalizable_diagonalizable M).isMultiplicativeType

/-- For `M` free, `D_S(M)` is a torus. -/
theorem isTorus_diagonalizable (M : Type u) [AddCommGroup M] [AddGroup.FG M] [Module.Free ℤ M] :
    IsTorus (diagonalizable S M) :=
  (isSplitTorus_diagonalizable M).isTorus

/-- Being of multiplicative type is invariant under isomorphism. -/
theorem IsMultiplicativeType.of_iso (hG : IsMultiplicativeType G) (e : G ≅ H) :
    IsMultiplicativeType H :=
  exists_cover_of_iso (P := IsDiagonalizable) (fun e hG ↦ hG.of_iso e) e hG

/-- Being a torus is invariant under isomorphism. -/
theorem IsTorus.of_iso (hG : IsTorus G) (e : G ≅ H) : IsTorus H :=
  exists_cover_of_iso (P := IsSplitTorus) (fun e hG ↦ hG.of_iso e) e hG

/-- **Groups of multiplicative type are stable under base change** (SGA 3, Exp. IX, 1.5 a)). -/
theorem IsMultiplicativeType.baseChange (hG : IsMultiplicativeType G) {S' : Scheme.{u}}
    (f : S' ⟶ S) : IsMultiplicativeType ((Over.pullback f).mapGrp.obj G) :=
  exists_cover_baseChange (P := IsDiagonalizable) (fun e hG ↦ hG.of_iso e)
    (fun f _ hG ↦ hG.baseChange f) f hG

/-- **Tori are stable under base change** (SGA 3, Exp. IX, 1.5 a)). -/
theorem IsTorus.baseChange (hG : IsTorus G) {S' : Scheme.{u}} (f : S' ⟶ S) :
    IsTorus ((Over.pullback f).mapGrp.obj G) :=
  exists_cover_baseChange (P := IsSplitTorus) (fun e hG ↦ hG.of_iso e)
    (fun f _ hG ↦ hG.baseChange f) f hG

/-- **Groups of multiplicative type are stable under products** over the base. -/
theorem IsMultiplicativeType.tensorObj (hG : IsMultiplicativeType G)
    (hH : IsMultiplicativeType H) : IsMultiplicativeType (G ⊗ H) :=
  exists_cover_tensorObj (P := IsDiagonalizable) (fun e hG ↦ hG.of_iso e)
    (fun f _ hG ↦ hG.baseChange f) (fun hG hH ↦ hG.tensorObj hH) hG hH

/-- **Tori are stable under products** over the base. -/
theorem IsTorus.tensorObj (hG : IsTorus G) (hH : IsTorus H) : IsTorus (G ⊗ H) :=
  exists_cover_tensorObj (P := IsSplitTorus) (fun e hG ↦ hG.of_iso e)
    (fun f _ hG ↦ hG.baseChange f) (fun hG hH ↦ hG.tensorObj hH) hG hH

/-- **Being of multiplicative type is fppf-local on the base** (SGA 3, Exp. IX, 1.5 b)): for an
fppf cover `{Uᵢ ⟶ S}`, `G` is of multiplicative type exactly when every base change `G_{Uᵢ}`
is. -/
theorem isMultiplicativeType_iff_of_cover (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S) :
    IsMultiplicativeType G ↔ ∀ i, IsMultiplicativeType ((Over.pullback (𝒰.f i)).mapGrp.obj G) :=
  ⟨fun hG _ ↦ hG.baseChange _,
    exists_cover_of_cover (P := IsDiagonalizable) (fun e hG ↦ hG.of_iso e) 𝒰⟩

/-- **Being a torus is fppf-local on the base** (SGA 3, Exp. IX, 1.5 b)): for an fppf cover
`{Uᵢ ⟶ S}`, `G` is a torus exactly when every base change `G_{Uᵢ}` is. -/
theorem isTorus_iff_of_cover (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S) :
    IsTorus G ↔ ∀ i, IsTorus ((Over.pullback (𝒰.f i)).mapGrp.obj G) :=
  ⟨fun hG _ ↦ hG.baseChange _,
    exists_cover_of_cover (P := IsSplitTorus) (fun e hG ↦ hG.of_iso e) 𝒰⟩

/-- A property of morphisms, local on the target and satisfying fppf descent, holds for the
structure morphism of `G` if `G` becomes, after base change to the members of an fppf cover, a
group whose structure morphism has it. -/
private theorem hom_mem_of_exists_cover {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    {R : ∀ {T : Scheme.{u}}, Grp (Over T) → Prop}
    (hR : ∀ {T : Scheme.{u}} {H : Grp (Over T)}, R H → P H.X.hom)
    (hG : ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S,
      ∀ i, R ((Over.pullback (𝒰.f i)).mapGrp.obj G)) :
    P G.X.hom := by
  obtain ⟨𝒰, h⟩ := hG
  refine MorphismProperty.of_pullback_snd_of_fppfCover G.X.hom 𝒰 fun i ↦ ?_
  have := hR (h i)
  rw [Functor.mapGrp_obj_X] at this
  simpa only [Over.pullback_obj_hom] using this

/-- **A group of multiplicative type is affine over the base** (SGA 3, Exp. IX, 2.1 a)). -/
theorem IsMultiplicativeType.isAffineHom (hG : IsMultiplicativeType G) : IsAffineHom G.X.hom :=
  have := MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation
    @IsAffineHom.{u}
  hom_mem_of_exists_cover (P := @IsAffineHom) (R := IsDiagonalizable)
    IsDiagonalizable.isAffineHom (isMultiplicativeType_iff.mp hG)

/-- **A group of multiplicative type is flat over the base** (SGA 3, Exp. IX, 2.1 a)). -/
theorem IsMultiplicativeType.flat (hG : IsMultiplicativeType G) : Flat G.X.hom :=
  have : IsZariskiLocalAtTarget @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @Flat
  hom_mem_of_exists_cover (P := @Flat) (R := IsDiagonalizable) IsDiagonalizable.flat
    (isMultiplicativeType_iff.mp hG)

/-- **A group of multiplicative type is locally of finite presentation over the base**
(SGA 3, Exp. IX, 2.1 b)). -/
theorem IsMultiplicativeType.locallyOfFinitePresentation (hG : IsMultiplicativeType G) :
    LocallyOfFinitePresentation G.X.hom :=
  have : IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFinitePresentation
  hom_mem_of_exists_cover (P := @LocallyOfFinitePresentation) (R := IsDiagonalizable)
    IsDiagonalizable.locallyOfFinitePresentation (isMultiplicativeType_iff.mp hG)

/-- **A torus is smooth over the base** (SGA 3, Exp. IX, 2.1 e)). -/
theorem IsTorus.smooth (hG : IsTorus G) : Smooth G.X.hom :=
  have : IsZariskiLocalAtTarget @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @Smooth
  have := MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation
    @Smooth.{u}
  hom_mem_of_exists_cover (P := @Smooth) (R := IsSplitTorus) IsSplitTorus.smooth
    (isTorus_iff.mp hG)

/-- **Smoothness of a group of multiplicative type** (SGA 3, Exp. IX, 2.1 e)). Let `G` be split by
an fppf cover `{Uᵢ ⟶ S}`, as `G_{Uᵢ} ≅ D_{Uᵢ}(Mᵢ)`. Then `G` is smooth over `S` exactly when, for
every `i`, the order of the torsion subgroup of `Mᵢ` is invertible on `Uᵢ`. So the condition on
one splitting cover implies it on every other. For instance `μ_p = D(ℤ/p)` over `𝔽_p` is not
smooth, while every `D_S(ℤⁿ)` is. -/
theorem smooth_iff_forall_isInvertibleOn_of_cover (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S)
    (M : 𝒰.I₀ → Type u) [∀ i, AddCommGroup (M i)] [∀ i, AddGroup.FG (M i)]
    (e : ∀ i, (Over.pullback (𝒰.f i)).mapGrp.obj G ≅ diagonalizable (𝒰.X i) (M i)) :
    Smooth G.X.hom ↔ ∀ i, (𝒰.X i).IsInvertibleOn (Nat.card (AddCommGroup.torsion (M i))) := by
  have : IsZariskiLocalAtTarget @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @Smooth
  have : MorphismProperty.RespectsIso @Smooth.{u} := this.toRespects
  have := MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation
    @Smooth.{u}
  -- The base change of `G` to `Uᵢ`, which is `D_{Uᵢ}(Mᵢ)`, has structure morphism
  -- `pullback.snd G.X.hom (𝒰.f i)` by the definition of `Over.pullback` (`Over.pullback_obj_hom`).
  have key (i : 𝒰.I₀) : Smooth (pullback.snd G.X.hom (𝒰.f i)) ↔
      (𝒰.X i).IsInvertibleOn (Nat.card (AddCommGroup.torsion (M i))) :=
    (MorphismProperty.over_iso_iff @Smooth ((Grp.forget _).mapIso (e i))).trans
      (smooth_diagonalizable_iff (M i))
  simp_rw [← key]
  exact ⟨fun _ _ ↦ inferInstance, MorphismProperty.of_pullback_snd_of_fppfCover G.X.hom 𝒰⟩

end TauCeti.GroupScheme
