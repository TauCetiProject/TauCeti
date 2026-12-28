/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.GmGrp
public import TauCeti.AlgebraicGeometry.Sites.Big.Kummer
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheafify
public import TauCeti.CategoryTheory.Sites.ComparableTopologies
public import TauCeti.CategoryTheory.Sites.ULift

/-!
# Lifting fpqc sheaves of abelian groups to fppf coefficients

Let `S` be a scheme in `Type u`. The big fppf site `Over S` has objects in `Type (u + 1)` and
morphisms in `Type u`. For presheaves with values in `AddCommGrpCat.{u}` on it, Mathlib's
sheafification is not available, since the plus construction takes colimits over covering sieves,
which are only `(u + 1)`-small; so abelian sheaves in `AddCommGrpCat.{u}` on it are not known to
form an abelian category. With values in `AddCommGrpCat.{u + 1}` sheafification exists, and these
sheaves form a Grothendieck abelian category
(`CategoryTheory.Sheaf.instIsGrothendieckAbelianAddCommGrpCat`), which has injective resolutions and
`Ext` groups. They are the coefficients of fppf cohomology.

The sheaves of the big site in `TauCeti/AlgebraicGeometry/Sites/Big/StructureSheaf.lean`, such as
`𝔾_a`, `𝔾_m` and `μ_n`, are sheaves of abelian groups in `AddCommGrpCat.{u}` for the fpqc topology.
This file defines their lift `AlgebraicGeometry.Scheme.fppfSheafLift S` to fppf coefficients:
restriction to the coarser fppf topology, followed by the universe lift
`sheafCompose _ AddCommGrpCat.uliftFunctor.{u + 1}` (the lift Mathlib's
`AlgebraicGeometry.Scheme.EllAdicCohomology` applies to pro-étale sheaves). On sheaves that are
already fppf sheaves in `AddCommGrpCat.{u}`, such as the Kummer sequence of
`AlgebraicGeometry.Scheme.kummerSequence`, the lift is the second step alone.

The lift is fully faithful and left exact, as both steps are. Since an epimorphism of fpqc sheaves
need not be locally surjective for the fppf topology, exactness on the right needs that hypothesis:
the lift carries a sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of fpqc sheaves whose first map is a kernel of
the second to a short exact sequence of fppf sheaves as soon as the second map is fppf-locally
surjective (`AlgebraicGeometry.Scheme.shortExact_map_fppfSheafLift`). This applies to
the Kummer sequence `0 → μ_n → 𝔾_m → 𝔾_m → 0` for every positive `n`, since the `n`-th power map
is fppf-locally surjective
(`AlgebraicGeometry.Scheme.kummerSequence_map_fppfSheafLift_shortExact`).

## Main declarations

* `AlgebraicGeometry.Scheme.fppfSheafLift`: the lift of abelian fpqc sheaves on `Over S` in
  `AddCommGrpCat.{u}` to abelian fppf sheaves in `AddCommGrpCat.{u + 1}`.
* `AlgebraicGeometry.Scheme.fppfSheafLiftObjEquiv`: the sections of the lift are the lifted
  sections; `fppfSheafLift_obj_map_apply` and `fppfSheafLift_map_hom_app_apply` compute restriction
  maps and lifted morphisms on them.
* `AlgebraicGeometry.Scheme.fullyFaithfulFppfSheafLift`: the lift is fully faithful.
* `AlgebraicGeometry.Scheme.fppfSheafLiftOverMapPullbackIso`: the lift commutes with restriction to
  the big site of another base, and `AlgebraicGeometry.Scheme.fppfSheafLiftGmOverMapPullbackIso`:
  the lift of `𝔾_m` restricts to the lift of `𝔾_m`.
* `AlgebraicGeometry.Scheme.shortExact_map_fppfSheafLift`: it carries a kernel sequence with
  fppf-locally surjective second map to a short exact sequence.
* `AlgebraicGeometry.Scheme.kummerSequence_map_fppfSheafLift_shortExact`: the lift of the Kummer
  sequence is short exact for every positive exponent.
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u})

/-- The lift of abelian sheaves on the big fpqc site `Over S` to the coefficients of fppf
cohomology: an fpqc sheaf with values in `AddCommGrpCat.{u}` is regarded as a sheaf for the coarser
fppf topology, and its universe is then lifted to `AddCommGrpCat.{u + 1}`, where abelian fppf
sheaves form a Grothendieck abelian category. -/
noncomputable abbrev fppfSheafLift :
    Sheaf (fpqcTopology.over S) AddCommGrpCat.{u} ⥤
      Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1} :=
  (𝟭 (Over S)).sheafPushforwardContinuous AddCommGrpCat.{u} (fppfTopology.over S)
      (fpqcTopology.over S) ⋙
    sheafCompose (fppfTopology.over S) AddCommGrpCat.uliftFunctor.{u + 1}

/-- The sections of the fppf lift of `F` are the lifted sections of `F`. -/
noncomputable def fppfSheafLiftObjEquiv (F : Sheaf (fpqcTopology.over S) AddCommGrpCat.{u})
    (T : Over S) :
    ULift.{u + 1} (F.obj.obj (op T)) ≃+ ((fppfSheafLift S).obj F).obj.obj (op T) :=
  AddEquiv.refl _

variable {S} in
/-- Sections of the fppf lift of `F` are restricted by restricting the underlying sections. -/
@[simp↓]
lemma fppfSheafLift_obj_map_apply (F : Sheaf (fpqcTopology.over S) AddCommGrpCat.{u})
    {T T' : Over S} (f : T ⟶ T') (a : ULift.{u + 1} (F.obj.obj (op T'))) :
    ((fppfSheafLift S).obj F).obj.map f.op (fppfSheafLiftObjEquiv S F T' a) =
      fppfSheafLiftObjEquiv S F T (ULift.up (F.obj.map f.op a.down)) := by
  -- The section equivalences are definitionally the identity on lifted sections.
  rfl

variable {S} in
/-- The fppf lift of a morphism `φ` acts on sections as `φ` does on the underlying sections. -/
@[simp↓]
lemma fppfSheafLift_map_hom_app_apply {F G : Sheaf (fpqcTopology.over S) AddCommGrpCat.{u}}
    (φ : F ⟶ G) (T : Over S) (a : ULift.{u + 1} (F.obj.obj (op T))) :
    ((fppfSheafLift S).map φ).hom.app (op T) (fppfSheafLiftObjEquiv S F T a) =
      fppfSheafLiftObjEquiv S G T (ULift.up (φ.hom.app (op T) a.down)) := by
  -- The section equivalences are definitionally the identity on lifted sections.
  rfl

/-- The sections of the fppf lift of the additive group are the lifted functions. -/
noncomputable def fppfSheafLiftGaObjEquiv (T : Over S) :
    ULift.{u + 1} Γ(T.left, ⊤) ≃+ ((fppfSheafLift S).obj (Ga S)).obj.obj (op T) :=
  AddEquiv.refl _

/-- Restriction of an arbitrary section is computed by passing to its lifted function. -/
@[simp↓]
lemma fppfSheafLift_Ga_map_apply {T T' : Over S} (f : T ⟶ T')
    (a : ((fppfSheafLift S).obj (Ga S)).obj.obj (op T')) :
    ((fppfSheafLift S).obj (Ga S)).obj.map f.op a =
      fppfSheafLiftGaObjEquiv S T
        (ULift.up (f.left.appTop.hom ((fppfSheafLiftGaObjEquiv S T').symm a).down)) := by
  -- The section equivalences are definitionally the identity on lifted functions.
  rfl

/-- The sections of the fppf lift of the multiplicative group are the lifted units. -/
noncomputable def fppfSheafLiftGmObjEquiv (T : Over S) :
    ULift.{u + 1} (Additive Γ(T.left, ⊤)ˣ) ≃+
      ((fppfSheafLift S).obj (Gm S)).obj.obj (op T) :=
  fppfSheafLiftObjEquiv S (Gm S) T

/-- Restriction of an arbitrary section is computed by passing to its lifted unit. -/
@[simp↓]
lemma fppfSheafLift_Gm_map_apply {T T' : Over S} (f : T ⟶ T')
    (a : ((fppfSheafLift S).obj (Gm S)).obj.obj (op T')) :
    ((fppfSheafLift S).obj (Gm S)).obj.map f.op a =
      fppfSheafLiftGmObjEquiv S T
        (ULift.up (Additive.ofMul (Units.map f.left.appTop.hom
          ((fppfSheafLiftGmObjEquiv S T').symm a).down.toMul))) := by
  -- The section equivalences are definitionally the identity on lifted units.
  rfl

variable {S} in
/-- The lift to fppf coefficients commutes with restriction to the big site of `T`, along
`f : T ⟶ S`. -/
noncomputable def fppfSheafLiftOverMapPullbackIso {T : Scheme.{u}} (f : T ⟶ S)
    (F : Sheaf (fpqcTopology.over S) AddCommGrpCat.{u}) :
    (fppfTopology.overMapPullback AddCommGrpCat.{u + 1} f).obj ((fppfSheafLift S).obj F) ≅
      (fppfSheafLift T).obj ((fpqcTopology.overMapPullback AddCommGrpCat.{u} f).obj F) :=
  -- Both sheaves have the same sections and restriction maps, by definition.
  Iso.refl _

variable {S} in
@[simp↓]
lemma fppfSheafLiftOverMapPullbackIso_hom_hom_app_apply {T : Scheme.{u}} (f : T ⟶ S)
    (F : Sheaf (fpqcTopology.over S) AddCommGrpCat.{u}) (X : (Over T)ᵒᵖ)
    (a : ((fppfTopology.overMapPullback AddCommGrpCat.{u + 1} f).obj
      ((fppfSheafLift S).obj F)).obj.obj X) :
    (fppfSheafLiftOverMapPullbackIso f F).hom.hom.app X a = a :=
  (rfl)

variable {S} in
@[simp↓]
lemma fppfSheafLiftOverMapPullbackIso_inv_hom_app_apply {T : Scheme.{u}} (f : T ⟶ S)
    (F : Sheaf (fpqcTopology.over S) AddCommGrpCat.{u}) (X : (Over T)ᵒᵖ)
    (a : ((fppfSheafLift T).obj
      ((fpqcTopology.overMapPullback AddCommGrpCat.{u} f).obj F)).obj.obj X) :
    (fppfSheafLiftOverMapPullbackIso f F).inv.hom.app X a = a :=
  (rfl)

variable {S} in
/-- The restriction of the lift of `𝔾_m` of `S` to the big fppf site of `T`, along `f : T ⟶ S`, is
the lift of `𝔾_m` of `T`. -/
noncomputable def fppfSheafLiftGmOverMapPullbackIso {T : Scheme.{u}} (f : T ⟶ S) :
    (fppfTopology.overMapPullback AddCommGrpCat.{u + 1} f).obj ((fppfSheafLift S).obj (Gm S)) ≅
      (fppfSheafLift T).obj (Gm T) :=
  fppfSheafLiftOverMapPullbackIso f (Gm S) ≪≫ (fppfSheafLift T).mapIso (GmOverMapPullbackIso f)

variable {S} in
@[simp↓]
lemma fppfSheafLiftGmOverMapPullbackIso_hom_hom_app_apply {T : Scheme.{u}} (f : T ⟶ S)
    (X : (Over T)ᵒᵖ) (a : ((fppfTopology.overMapPullback AddCommGrpCat.{u + 1} f).obj
      ((fppfSheafLift S).obj (Gm S))).obj.obj X) :
    (fppfSheafLiftGmOverMapPullbackIso f).hom.hom.app X a = a :=
  -- the lift of a morphism of sheaves acts on the underlying section `a.down`
  congrArg ULift.up (GmOverMapPullbackIso_hom_hom_app_apply f X a.down)

variable {S} in
@[simp↓]
lemma fppfSheafLiftGmOverMapPullbackIso_inv_hom_app_apply {T : Scheme.{u}} (f : T ⟶ S)
    (X : (Over T)ᵒᵖ) (a : ((fppfSheafLift T).obj (Gm T)).obj.obj X) :
    (fppfSheafLiftGmOverMapPullbackIso f).inv.hom.app X a = a :=
  -- the lift of a morphism of sheaves acts on the underlying section `a.down`
  congrArg ULift.up (GmOverMapPullbackIso_inv_hom_app_apply f X a.down)

/-- The generic lifted multiplicative group on the fppf site agrees with the fppf lift
of the multiplicative group used in the lifted Kummer sequence. -/
noncomputable def GmULiftFppfIso :
    GmULift S fppfTopology fppfTopology_le_fpqcTopology ≅ (fppfSheafLift S).obj (Gm S) :=
  ((fullyFaithfulSheafToPresheaf (fppfTopology.over S) AddCommGrpCat).preimageIso
    (NatIso.ofComponents (fun U ↦
      (GmULiftObjEquiv (hJ := fppfTopology_le_fpqcTopology) U.unop).toAddCommGrpIso)
      (fun f ↦ by
        ext a
        -- Restriction along the identity preserves the original map of units before lifting.
        exact (GmULift_map_GmULiftObjEquiv
          (hJ := fppfTopology_le_fpqcTopology) f.unop a).symm))).symm

/-- The comparison computes by identifying a section with its lifted unit. -/
@[simp↓]
lemma GmULiftFppfIso_hom_app (T : Over S)
    (a : (GmULift S fppfTopology fppfTopology_le_fpqcTopology).obj.obj (op T)) :
    (GmULiftFppfIso S).hom.hom.app (op T) a =
      fppfSheafLiftGmObjEquiv S T ((GmULiftObjEquiv
        (hJ := fppfTopology_le_fpqcTopology) T).symm a) := by
  -- The additive section equivalence for the fppf lift is definitionally the identity.
  rfl

/-- The inverse comparison identifies a lifted unit with its generic section. -/
@[simp↓]
lemma GmULiftFppfIso_inv_app (T : Over S)
    (a : ((fppfSheafLift S).obj (Gm S)).obj.obj (op T)) :
    (GmULiftFppfIso S).inv.hom.app (op T) a =
      GmULiftObjEquiv (hJ := fppfTopology_le_fpqcTopology) T
        ((fppfSheafLiftGmObjEquiv S T).symm a) := by
  -- The preimage isomorphism acts on sections by the generic coefficient equivalence,
  -- since the fppf section equivalence is definitionally the identity.
  rfl

/-- The lift of abelian fpqc sheaves to fppf coefficients is fully faithful: regarding an fpqc
sheaf as an fppf sheaf is fully faithful, and so is lifting the universe of abelian groups. -/
noncomputable def fullyFaithfulFppfSheafLift : (fppfSheafLift S).FullyFaithful :=
  (TauCeti.CategoryTheory.fullyFaithfulSheafPushforwardContinuousId _ _ _).comp
    (fullyFaithfulSheafCompose _ AddCommGrpCat.uliftFunctorFullyFaithful)

/- The lift is left exact: both steps preserve the limits of sheaves, which are computed on
sections. -/
example : PreservesFiniteLimits (fppfSheafLift S) :=
  inferInstance

variable {S}

/-- **The fppf lift of a short exact sequence.** Let `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` be a complex of
abelian fpqc sheaves on `Over S` whose first map is a kernel of the second. If the second map is
locally surjective for the fppf topology, then its lift to fppf coefficients is a short exact
sequence of abelian fppf sheaves. -/
theorem shortExact_map_fppfSheafLift
    {T : ShortComplex (Sheaf (fpqcTopology.over S) AddCommGrpCat.{u})}
    (hT : IsLimit (KernelFork.ofι T.f T.zero))
    (hg : Presheaf.IsLocallySurjective (fppfTopology.over S) T.g.hom) :
    (T.map (fppfSheafLift S)).ShortExact := by
  let R := (𝟭 (Over S)).sheafPushforwardContinuous AddCommGrpCat.{u} (fppfTopology.over S)
    (fpqcTopology.over S)
  -- Restricting along the identity keeps the underlying presheaf of `T.g`, so `hg` says that its
  -- restriction `R.map T.g` is a locally surjective morphism of fppf sheaves.
  have : Sheaf.IsLocallySurjective (T.map R).g := hg
  exact ShortComplex.shortExact_map_sheafCompose_addCommGrpCat_uliftFunctor (S := T.map R)
    (KernelFork.mapIsLimit _ hT R)

variable (S) in
/-- **The lifted Kummer sequence is exact.** For every positive integer `n`, the lift to fppf
coefficients of the Kummer sequence `0 → μ_n → 𝔾_m → 𝔾_m → 0` of fpqc sheaves on `Over S` is a
short exact sequence of abelian fppf sheaves, since the `n`-th power map of `𝔾_m` is fppf-locally
surjective. This includes exponents divisible by a residue characteristic of `S`. -/
@[stacks 040N]
theorem kummerSequence_map_fppfSheafLift_shortExact {n : ℕ} (hn : n ≠ 0) :
    ((kummerSequence S fpqcTopology n).map (fppfSheafLift S)).ShortExact :=
  shortExact_map_fppfSheafLift (isLimitMuKernelForkMap S fpqcTopology n)
    (isLocallySurjective_powHom_fppf S le_rfl hn)

end AlgebraicGeometry.Scheme
