/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Level
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.SIdeles
public import TauCeti.NumberTheory.ClassFieldTheory.UnitsLayer
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.InnerConjugation
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality
import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisDescent

/-!
# Every layer of the idele-class formation as a Galois module

Let `K` be a number field and `V ◁ U` a finite normal layer of the idele-class formation
`globalFormation K`, whose ground subgroup `U` is any open subgroup of `G_K`. Let `E` be the fixed
field of `V`, a finite subextension of `Kˢ/K`, let `F` be a field over which `E` is an algebra,
and let `e : U ⧸ V ≃* Gal(E/F)` send the class of each `u ∈ U` to the restriction of `u`
to `E`. Such an `e` is unique when it exists, and it exists when `F` is the fixed field of `U`, by
the Galois correspondence for `Kˢ/K`.

The coefficient module `(C_{Kˢ})^V` of the layer is the idele class group `C_E` of `E`, through
`ideleClassLevelEquiv`. This file proves that, along `e`, this identification intertwines the
action of `U ⧸ V` on the layer with the Galois action of `Gal(E/F)` on `C_E`, the module of
`TauCeti.ClassFieldTheory.ideleClassRep F E` (`NormalLayer.ideleClassLevelEquiv_ρ`).
Consequently the cohomology of the layer is the Galois cohomology `Hⁿ(Gal(E/F), C_E)` in every
degree (`NormalLayer.ideleClassCohomologyEquiv`), its Tate cohomology is the Tate cohomology
`Hⁿ_T(Gal(E/F), C_E)` in every integer degree (`NormalLayer.ideleClassTateCohomologyIso`), and
its Herbrand quotient is `h(C_E)`, computed for the action of `Gal(E/F)`
(`NormalLayer.herbrandQuotient_rep_globalFormation`).

For a finite Galois extension `L/K` given abstractly, the layer of `fixingOpenNormalSubgroup K L`
has fixed field the image `E` of a `K`-embedding `ι : L →ₐ[K] Kˢ`, and `C_E` is `C_L` transported
along `ι`. A `K`-isomorphism of extensions identifies the cohomology of their idele classes
(`ideleClassCohomologyCongr`), so the cohomology of the layer is `Hⁿ(Gal(L/K), C_L)`
(`globalLayerCohomologyEquiv`). Inner automorphisms act trivially on cohomology, so neither
identification depends on the chosen isomorphism of extensions or on `ι`
(`AlgEquiv.ideleClassCohomologyCongr_eq`, `AlgHom.globalLayerCohomologyEquiv_eq`).
This is the form in which vanishing statements on the layers of `globalFormation K`, such as that
of `H¹`, apply to the idele classes of a finite Galois extension.

The reductions of `TauCeti.NumberTheory.ClassFieldTheory.Formation.PrimeDegree` derive the
vanishing of `H¹` and the bound `#H² ∣ [U : V]` for a layer from the two fundamental inequalities
on all the layers of prime degree inside it, and the ground subgroups of those layers are proper
open subgroups of `G_K` in general. The Herbrand quotient of each such layer is the Herbrand
quotient of the idele classes of a cyclic extension `E/F` of number fields, which
`TauCeti.ClassFieldTheory.herbrandQuotient_ideleClassRep` reduces to the `S`-ideles and the
`S`-units of `E`.

## Main results

* `TauCeti.ClassFieldTheory.NormalLayer.ideleClassLevelEquiv_ρ`: the identification
  of `C_E` with the coefficient module of the layer is equivariant along `e`.
* `TauCeti.ClassFieldTheory.NormalLayer.isIntertwiningMap_ideleClassLevelEquiv`: the same
  statement in the form of a compatible pair, as taken by the change-of-group maps of cohomology.
* `TauCeti.ClassFieldTheory.NormalLayer.ideleClassCohomologyEquiv`: the cohomology of the layer is
  `Hⁿ(Gal(E/F), C_E)`.
* `TauCeti.ClassFieldTheory.NormalLayer.ideleClassTateCohomologyIso`: the Tate cohomology of the
  layer is `Hⁿ_T(Gal(E/F), C_E)`.
* `TauCeti.ClassFieldTheory.NormalLayer.herbrandQuotient_rep_globalFormation`: the Herbrand
  quotient of the layer is `h(C_E)`.
* `TauCeti.ClassFieldTheory.ideleClassCohomologyCongr`: a `K`-isomorphism `L ≃ₐ[K] M` identifies
  `Hⁿ(Aut(L/K), C_L)` with `Hⁿ(Aut(M/K), C_M)`.
* `AlgEquiv.ideleClassCohomologyCongr_eq`: this identification does not depend on
  the isomorphism `L ≃ₐ[K] M`.
* `TauCeti.ClassFieldTheory.globalLayerCohomologyEquiv`: the cohomology of the layer of a finite
  Galois extension `L/K` is `Hⁿ(Gal(L/K), C_L)`.
* `AlgHom.globalLayerCohomologyEquiv_eq`: this identification does not depend on
  the embedding `ι : L →ₐ[K] Kˢ`.
* `TauCeti.ClassFieldTheory.ideleClassInfl`: inflation
  `Hⁿ(Aut(L/K), C_L) → Hⁿ(Aut(M/K), C_M)` in a tower, and
  `AlgHom.ideleClassInfl_globalLayerCohomologyEquiv`: it corresponds to inflation of layers.
* `TauCeti.ClassFieldTheory.subsingleton_groupCohomology_ideleClassRep_iff_subsingleton_H`:
  `Hⁿ(Gal(L/K), C_L)` vanishes exactly when the cohomology of the layer does.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter VII, §§4–5.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §§2 and 4.
-/

public section

noncomputable section

open IntermediateField NumberField
open scoped AdeleGaloisAction

namespace TauCeti.ClassFieldTheory.NormalLayer

variable {K : Type} [Field K] [NumberField K] (L : NormalLayer (AbsoluteGaloisGroup K))
  {E : IntermediateField K (SeparableClosure K)} [NumberField E] {F : Type} [Field F]
  [Algebra F E] (hE : fixedField L.top.toSubgroup = E) {e : L.Gal ≃* Gal(E/F)}
  (he : ∀ (u : L.ground) (x : E),
    ((e u x : E) : SeparableClosure K) = (u : AbsoluteGaloisGroup K) x)

/-! ### The coefficient module -/

include he in
/-- **The coefficient module of a layer of the idele-class formation is `C_E` as a Galois
module**: if `E` is the fixed field of the top subgroup of the layer and `e : U ⧸ V ≃* Gal(E/F)`
sends the class of each `u` to its restriction to `E`, then `τ ∈ Gal(E/F)` acts on `C_E` as
`e⁻¹ τ` acts on the coefficient module `(C_{Kˢ})^V` of the layer, through `ideleClassLevelEquiv`. -/
theorem ideleClassLevelEquiv_ρ (τ : Gal(E/F)) (c : (ideleClassRep F E).V) :
    ideleClassLevelEquiv hE ((ideleClassRep F E).ρ τ c) =
      (L.rep (globalFormation K)).ρ (e.symm τ) (ideleClassLevelEquiv hE c) := by
  obtain ⟨γ, rfl⟩ := e.surjective τ
  rw [MulEquiv.symm_apply_apply]
  induction γ using QuotientGroup.induction_on with | H u => ?_
  obtain ⟨a, rfl⟩ : ∃ a : IdeleGroup (𝓞 E) E,
      (Additive.ofMul (a : IdeleClassGroup (𝓞 E) E) : (ideleClassRep F E).V) = c :=
    (QuotientGroup.mk_surjective (Additive.toMul c)).imp fun _ ha ↦ congrArg Additive.ofMul ha
  -- `e u` acts on the class of an idele `a` of `E` through the adele ring of `E`, which is how `u`
  -- acts on the class of `a` read as an idele of `Kˢ`.
  rw [ideleClassRep_ρ_mk]
  exact Subtype.ext ((ideleClassLevelEquiv_units_map_adeleEquiv hE (u : AbsoluteGaloisGroup K)
    (e u).toRingEquiv (he u) a).trans (L.rep_ρ_mk_apply_coe _ u _).symm)

include he in
/-- `ideleClassLevelEquiv` and the inverse of `e` form a compatible pair, in the form taken by the
change-of-group maps of Tate cohomology. -/
theorem isIntertwiningMap_ideleClassLevelEquiv :
    (ideleClassRep F E).ρ.IsIntertwiningMap
      ((L.rep (globalFormation K)).ρ.comp (e.symm : Gal(E/F) →* L.Gal))
      ((ideleClassLevelEquiv hE : (ideleClassRep F E).V ≃+ (L.rep (globalFormation K)).V)
        |>.toIntLinearEquiv.toLinearMap) :=
  ⟨L.ideleClassLevelEquiv_ρ hE he⟩

/-! ### Cohomology and the Herbrand quotient -/

/-- **The cohomology of a layer of the idele-class formation is the Galois cohomology of the
idele classes**: if `E` is the fixed field of the top subgroup of the layer and
`e : U ⧸ V ≃* Gal(E/F)` sends the class of each `u` to its restriction to `E`, then
`Hⁿ(U ⧸ V, (C_{Kˢ})^V) ≃ Hⁿ(Gal(E/F), C_E)` in every degree `n`. -/
def ideleClassCohomologyEquiv (n : ℕ) :
    L.H (globalFormation K) n ≃+ groupCohomology (ideleClassRep F E) n :=
  (groupCohomology.mapIso e.symm (ideleClassLevelEquiv hE).toIntLinearEquiv
    (fun τ ↦ LinearMap.ext (L.ideleClassLevelEquiv_ρ hE he τ))
    n).toLinearEquiv.toAddEquiv.symm

/-- `ideleClassCohomologyEquiv` is the inverse of the isomorphism `groupCohomology.mapIso` along
`e⁻¹` and `ideleClassLevelEquiv`. -/
@[simp]
theorem ideleClassCohomologyEquiv_apply (n : ℕ) (x : L.H (globalFormation K) n) :
    L.ideleClassCohomologyEquiv hE he n x =
      (groupCohomology.mapIso e.symm (ideleClassLevelEquiv hE).toIntLinearEquiv
        (fun τ ↦ LinearMap.ext (L.ideleClassLevelEquiv_ρ hE he τ)) n).inv x :=
  (rfl)

/-- The inverse of `ideleClassCohomologyEquiv` is the isomorphism `groupCohomology.mapIso` along
`e⁻¹` and `ideleClassLevelEquiv`. -/
@[simp]
theorem ideleClassCohomologyEquiv_symm_apply (n : ℕ)
    (x : groupCohomology (ideleClassRep F E) n) :
    (L.ideleClassCohomologyEquiv hE he n).symm x =
      (groupCohomology.mapIso e.symm (ideleClassLevelEquiv hE).toIntLinearEquiv
        (fun τ ↦ LinearMap.ext (L.ideleClassLevelEquiv_ρ hE he τ)) n).hom x :=
  (rfl)

/-- `ideleClassLevelEquiv hE`, read as a `ℤ`-linear equivalence from the coefficient module of
`ideleClassRep F E` to the coefficient module of the layer, sends `c` to
`ideleClassLevelEquiv hE c`. -/
theorem toIntLinearEquiv_ideleClassLevelEquiv_apply (c : (ideleClassRep F E).V) :
    (AddEquiv.toIntLinearEquiv (ideleClassLevelEquiv hE) :
        (ideleClassRep F E).V ≃ₗ[ℤ] (L.rep (globalFormation K)).V) c =
      ideleClassLevelEquiv hE c :=
  (rfl)

variable [NumberField F]

/-- **The Tate cohomology of a layer of the idele-class formation is the Tate cohomology of the
idele classes**: if `E` is the fixed field of the top subgroup of the layer and
`e : U ⧸ V ≃* Gal(E/F)` sends the class of each `u` to its restriction to `E`, then
`Hⁿ_T(U ⧸ V, (C_{Kˢ})^V) ≅ Hⁿ_T(Gal(E/F), C_E)` in every integer degree `n`. -/
def ideleClassTateCohomologyIso (n : ℤ) :
    L.TateH (globalFormation K) n ≅ tateCohomology (ideleClassRep F E) n :=
  (TateCohomology.mapIso e.symm (ideleClassLevelEquiv hE).toIntLinearEquiv
      (fun γ ↦ LinearMap.ext
          ((L.isIntertwiningMap_ideleClassLevelEquiv hE he).isIntertwining γ)) n).symm

/-- The forward map of `ideleClassTateCohomologyIso` is the inverse of the isomorphism
`TateCohomology.mapIso` along `e⁻¹` and `ideleClassLevelEquiv`. -/
@[simp]
theorem ideleClassTateCohomologyIso_hom (n : ℤ) :
    (L.ideleClassTateCohomologyIso hE he n).hom =
      (TateCohomology.mapIso e.symm (ideleClassLevelEquiv hE).toIntLinearEquiv
          (fun γ ↦ LinearMap.ext
              ((L.isIntertwiningMap_ideleClassLevelEquiv hE he).isIntertwining γ)) n).inv :=
  (rfl)

/-- The inverse of `ideleClassTateCohomologyIso` is the isomorphism `TateCohomology.mapIso` along
`e⁻¹` and `ideleClassLevelEquiv`. -/
@[simp]
theorem ideleClassTateCohomologyIso_inv (n : ℤ) :
    (L.ideleClassTateCohomologyIso hE he n).inv =
      (TateCohomology.mapIso e.symm (ideleClassLevelEquiv hE).toIntLinearEquiv
          (fun γ ↦ LinearMap.ext
              ((L.isIntertwiningMap_ideleClassLevelEquiv hE he).isIntertwining γ)) n).hom :=
  (rfl)

include hE he in
/-- **The Herbrand quotient of a layer of the idele-class formation is that of the idele
classes**: if `E` is the fixed field of the top subgroup of the layer and `e : U ⧸ V ≃* Gal(E/F)`
sends the class of each `u` to its restriction to `E`, then the coefficient module of the layer has
Herbrand quotient `h(C_E)`, computed for the action of `Gal(E/F)`. -/
theorem herbrandQuotient_rep_globalFormation :
    TateCohomology.herbrandQuotient (L.rep (globalFormation K)) =
      TateCohomology.herbrandQuotient (ideleClassRep F E) := by
  exact (TateCohomology.herbrandQuotient_eq_of_isIntertwiningMap
    (L.isIntertwiningMap_ideleClassLevelEquiv hE he)).symm

end TauCeti.ClassFieldTheory.NormalLayer

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] {L : Type} [Field L] [NumberField L] [Algebra K L]

/-! ### Transport along isomorphisms of extensions -/

section Congr

variable {M : Type} [Field M] [NumberField M] [Algebra K M]

/-- **The cohomology of the idele classes is invariant under isomorphism of extensions**: a
`K`-isomorphism `e : L ≃ₐ[K] M` identifies `Hⁿ(Aut(L/K), C_L)` with `Hⁿ(Aut(M/K), C_M)`, along
conjugation by `e` on the automorphism groups (`AlgEquiv.autCongr`) and transport of idele classes
on the coefficients (`GlobalNumberFields.ideleClassEquiv`). -/
def ideleClassCohomologyCongr (e : L ≃ₐ[K] M) (n : ℕ) :
    groupCohomology (ideleClassRep K L) n ≃+ groupCohomology (ideleClassRep K M) n :=
  (groupCohomology.mapIso e.autCongr
    (GlobalNumberFields.ideleClassEquiv (e : L ≃+* M)).toAdditive.toIntLinearEquiv
    (fun σ ↦ LinearMap.ext fun c ↦
      congrArg Additive.ofMul (GlobalNumberFields.ideleClassEquiv_smul e σ (Additive.toMul c)))
    n).toLinearEquiv.toAddEquiv

/-- Transport of idele classes along `e : L ≃+* M`, read as a `ℤ`-linear equivalence between the
coefficient modules of `ideleClassRep K L` and `ideleClassRep K M`, sends `c` to the transport of
`c`. -/
@[simp]
theorem _root_.RingEquiv.toIntLinearEquiv_toAdditive_ideleClassEquiv_apply (e : L ≃+* M)
    (c : (ideleClassRep K L).V) :
    (AddEquiv.toIntLinearEquiv (GlobalNumberFields.ideleClassEquiv e).toAdditive :
        (ideleClassRep K L).V ≃ₗ[ℤ] (ideleClassRep K M).V) c =
      Additive.ofMul (GlobalNumberFields.ideleClassEquiv e (Additive.toMul c)) :=
  (rfl)

/-- `ideleClassCohomologyCongr e` is the isomorphism `groupCohomology.mapIso` along `e.autCongr`
and the transport of idele classes. -/
theorem ideleClassCohomologyCongr_apply (e : L ≃ₐ[K] M) (n : ℕ)
    (x : groupCohomology (ideleClassRep K L) n) :
    ideleClassCohomologyCongr e n x =
      (groupCohomology.mapIso e.autCongr
        (GlobalNumberFields.ideleClassEquiv (e : L ≃+* M)).toAdditive.toIntLinearEquiv
        (fun σ ↦ LinearMap.ext fun c ↦
          congrArg Additive.ofMul (GlobalNumberFields.ideleClassEquiv_smul e σ (Additive.toMul c)))
        n).hom x :=
  (rfl)

/-- `ideleClassCohomologyCongr` takes a composite of isomorphisms of extensions to the composite
of the identifications. -/
theorem _root_.AlgEquiv.ideleClassCohomologyCongr_trans
    {N : Type} [Field N] [NumberField N] [Algebra K N]
    (e : L ≃ₐ[K] M) (f : M ≃ₐ[K] N) (n : ℕ) :
    ideleClassCohomologyCongr (e.trans f) n =
      (ideleClassCohomologyCongr e n).trans (ideleClassCohomologyCongr f n) := by
  ext x
  rw [AddEquiv.trans_apply, ideleClassCohomologyCongr_apply, ideleClassCohomologyCongr_apply,
    ideleClassCohomologyCongr_apply]
  simp only [groupCohomology.mapIso_hom]
  rw [← ModuleCat.comp_apply, ← groupCohomology.map_comp]
  refine DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (groupCohomology.map_congr
    (by rw [← AlgEquiv.autCongr_trans, MulEquiv.symm_trans, MulEquiv.toMonoidHom_trans]) ?_ n)) x
  ext c
  induction c using Additive.rec with
  | ofMul c =>
    exact congrArg Additive.ofMul (DFunLike.congr_fun
      (GlobalNumberFields.ideleClassEquiv_trans (e : L ≃+* M) (f : M ≃+* N)) c).symm

/-- An automorphism of `L/K` acts trivially on `Hⁿ(Aut(L/K), C_L)`: `τ` acts by conjugation on
`Aut(L/K)` and by transport along `τ` on `C_L`, and such a pair acts trivially on cohomology. -/
@[simp]
theorem _root_.AlgEquiv.ideleClassCohomologyCongr_self (τ : L ≃ₐ[K] L) (n : ℕ) :
    ideleClassCohomologyCongr τ n = AddEquiv.refl _ := by
  ext x
  rw [ideleClassCohomologyCongr_apply, AddEquiv.refl_apply, groupCohomology.mapIso_hom,
    TauCeti.groupCohomology.map_eq_id_of_inner τ _
      (fun σ ↦ AlgEquiv.ext fun x ↦ by simp [AlgEquiv.autCongr_apply, AlgEquiv.aut_inv]) _ _ ?_ n,
    ModuleCat.id_apply]
  exact fun c ↦ congrArg Additive.ofMul
    (GlobalNumberFields.ideleClass_smul_eq_ideleClassEquiv τ (Additive.toMul c)).symm

/-- **The identification of the idele-class cohomology of isomorphic extensions does not depend on
the isomorphism**: any two `K`-isomorphisms `L ≃ₐ[K] M` give the same
`ideleClassCohomologyCongr`. -/
theorem _root_.AlgEquiv.ideleClassCohomologyCongr_eq (e e' : L ≃ₐ[K] M) (n : ℕ) :
    ideleClassCohomologyCongr e n = ideleClassCohomologyCongr e' n := by
  have h : e.trans (e.symm.trans e') = e' := AlgEquiv.ext fun x ↦ by simp
  ext x
  rw [← h, AlgEquiv.ideleClassCohomologyCongr_trans, AlgEquiv.ideleClassCohomologyCongr_self,
    AddEquiv.trans_apply, AddEquiv.refl_apply]

end Congr

/-! ### Independence of the choices -/

/-- **The idele-class cohomology of a layer does not depend on the choices**: read the layer on its
fixed field `E` over `K` (`NormalLayer.ideleClassCohomologyEquiv`) and transport the result along
`φ : E ≃ₐ[K] M`. The identification of `Hⁿ` of the layer with `Hⁿ(Aut(M/K), C_M)` obtained in this
way is the same for every such `E`, `e` and `φ`. -/
theorem NormalLayer.ideleClassCohomologyEquiv_trans_ideleClassCohomologyCongr_eq
    [NumberField K] (L : NormalLayer (AbsoluteGaloisGroup K))
    {E E' : IntermediateField K (SeparableClosure K)} [NumberField E] [NumberField E']
    (hE : fixedField L.top.toSubgroup = E) (hE' : fixedField L.top.toSubgroup = E')
    {e : L.Gal ≃* Gal(E/K)} {e' : L.Gal ≃* Gal(E'/K)}
    (he : ∀ (u : L.ground) (x : E),
      ((e u x : E) : SeparableClosure K) = (u : AbsoluteGaloisGroup K) x)
    (he' : ∀ (u : L.ground) (x : E'),
      ((e' u x : E') : SeparableClosure K) = (u : AbsoluteGaloisGroup K) x)
    {M : Type} [Field M] [NumberField M] [Algebra K M] (φ : E ≃ₐ[K] M) (φ' : E' ≃ₐ[K] M)
    (n : ℕ) :
    (L.ideleClassCohomologyEquiv hE he n).trans (ideleClassCohomologyCongr φ n) =
      (L.ideleClassCohomologyEquiv hE' he' n).trans (ideleClassCohomologyCongr φ' n) := by
  obtain rfl : E = E' := hE.symm.trans hE'
  obtain rfl : e = e' := by
    refine MulEquiv.ext fun γ ↦ ?_
    induction γ using QuotientGroup.induction_on with
    | H u => exact AlgEquiv.ext fun x ↦ Subtype.ext ((he u x).trans (he' u x).symm)
  rw [AlgEquiv.ideleClassCohomologyCongr_eq φ φ']

/-! ### Inflation in a tower of extensions -/

section Inflation

open CategoryTheory

variable (K L)
variable (M : Type) [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  [Normal K L]

/-- For a tower `K ⊆ L ⊆ M` with `L/K` normal, extension of idele classes `C_L → C_M`, as a
morphism of representations of `Aut(M/K)`, where `Aut(M/K)` acts on `C_L` by restriction to
`L`. -/
def ideleClassInflHom :
    Rep.res (AlgEquiv.restrictNormalHom L) (ideleClassRep K L) ⟶ ideleClassRep K M :=
  Rep.ofHom
    { toLinearMap := (GlobalNumberFields.ideleClassExtension L M).toAdditive.toIntLinearMap
      isIntertwining' := fun σ ↦ LinearMap.ext fun c ↦
        congrArg Additive.ofMul
          (AlgEquiv.smul_ideleClassExtension L M σ (Additive.toMul c)).symm }

/-- `ideleClassInflHom` is extension of idele classes. -/
@[simp]
theorem ideleClassInflHom_hom_apply (c : (ideleClassRep K L).V) :
    (ideleClassInflHom K L M).hom c =
      Additive.ofMul (GlobalNumberFields.ideleClassExtension L M (Additive.toMul c)) :=
  (rfl)

/-- **Inflation of idele-class cohomology**: for a tower `K ⊆ L ⊆ M` with `L/K` normal, the map
`Hⁿ(Aut(L/K), C_L) → Hⁿ(Aut(M/K), C_M)` along restriction `Aut(M/K) → Aut(L/K)` and extension of
idele classes `C_L → C_M`. -/
def ideleClassInfl (n : ℕ) :
    groupCohomology (ideleClassRep K L) n ⟶ groupCohomology (ideleClassRep K M) n :=
  groupCohomology.map (AlgEquiv.restrictNormalHom L) (ideleClassInflHom K L M) n

/-- `ideleClassInfl` is the cohomology map of restriction of automorphisms and
`ideleClassInflHom`. -/
theorem ideleClassInfl_def (n : ℕ) :
    ideleClassInfl K L M n =
      groupCohomology.map (AlgEquiv.restrictNormalHom L) (ideleClassInflHom K L M) n :=
  (rfl)

/-- Inflating from `L` to `L` does nothing. -/
@[simp]
theorem ideleClassInfl_self (n : ℕ) : ideleClassInfl K L L n = 𝟙 _ := by
  have h : (ideleClassInflHom K L L).hom.toLinearMap =
      (𝟙 (ideleClassRep K L) : ideleClassRep K L ⟶ ideleClassRep K L).hom.toLinearMap := by
    refine LinearMap.ext fun c ↦ ?_
    exact congrArg Additive.ofMul (DFunLike.congr_fun
      (GlobalNumberFields.ideleClassExtension_self L) (Additive.toMul c))
  rw [ideleClassInfl_def, groupCohomology.map_congr (AlgEquiv.restrictNormalHom_id K L) h n,
    groupCohomology.map_id]

/-- **Inflation is transitive** along a tower `K ⊆ L ⊆ M ⊆ N` with `L/K` and `M/K` normal. -/
theorem ideleClassInfl_trans (N : Type) [Field N] [NumberField N] [Algebra K N] [Algebra L N]
    [Algebra M N] [IsScalarTower K L N] [IsScalarTower K M N] [IsScalarTower L M N] [Normal K M]
    (n : ℕ) :
    ideleClassInfl K L N n = ideleClassInfl K L M n ≫ ideleClassInfl K M N n := by
  rw [ideleClassInfl_def, ideleClassInfl_def, ideleClassInfl_def, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr
    (IsScalarTower.AlgEquiv.restrictNormalHom_comp K L M N) ?_ n
  refine LinearMap.ext fun c ↦ ?_
  exact congrArg Additive.ofMul (DFunLike.congr_fun
    (GlobalNumberFields.ideleClassExtension_comp L M N).symm (Additive.toMul c))

end Inflation

/-! ### The layer of a finite Galois extension -/

section Layer

variable [NumberField K] [IsGalois K L]

/-- **The cohomology of the layer of a finite Galois extension is the Galois cohomology of its
idele classes**: for `L/K` finite Galois and a `K`-embedding `ι : L →ₐ[K] Kˢ`, the cohomology of
the layer of `fixingOpenNormalSubgroup K L` in the idele-class formation is `Hⁿ(Gal(L/K), C_L)` in
every degree `n`. The layer is read on the image `E` of `ι` (`ideleClassCohomologyEquiv`), whose
Galois group is identified with `Gal(L/K)` by restriction along `ι` (`layerGalEquiv`), and `C_E`
is identified with `C_L` along `ι` (`ideleClassCohomologyCongr`). -/
def globalLayerCohomologyEquiv (ι : L →ₐ[K] SeparableClosure K) (n : ℕ) :
    (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).H (globalFormation K) n ≃+
      groupCohomology (ideleClassRep K L) n :=
  haveI : NumberField ι.fieldRange :=
    have : FiniteDimensional K ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
    .of_module_finite K _
  ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).ideleClassCohomologyEquiv
    (fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι)
    (e := (layerGalEquiv ι).trans ι.equivFieldRange.autCongr)
    (coe_autCongr_layerGalEquiv_mk_apply ι) n).trans
    (ideleClassCohomologyCongr ι.equivFieldRange.symm n)

/-- `globalLayerCohomologyEquiv ι` reads the layer on the image of `ι`
(`NormalLayer.ideleClassCohomologyEquiv`) and transports the result to `L` along `ι`
(`ideleClassCohomologyCongr`). -/
theorem globalLayerCohomologyEquiv_apply (ι : L →ₐ[K] SeparableClosure K) (n : ℕ)
    [NumberField ι.fieldRange]
    (x : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).H (globalFormation K) n) :
    globalLayerCohomologyEquiv ι n x =
      ideleClassCohomologyCongr ι.equivFieldRange.symm n
        ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).ideleClassCohomologyEquiv
          (fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι)
          (e := (layerGalEquiv ι).trans ι.equivFieldRange.autCongr)
          (coe_autCongr_layerGalEquiv_mk_apply ι) n x) :=
  (rfl)

/-- **The identification of the cohomology of the layer of a finite Galois extension with that of
its idele classes does not depend on the embedding**: `globalLayerCohomologyEquiv ι n` is the same
for every `K`-embedding `ι : L →ₐ[K] Kˢ`. -/
theorem _root_.AlgHom.globalLayerCohomologyEquiv_eq (ι ι' : L →ₐ[K] SeparableClosure K) (n : ℕ) :
    globalLayerCohomologyEquiv ι n = globalLayerCohomologyEquiv ι' n := by
  have := NumberField.of_ringEquiv _ _ ι.equivFieldRange.toRingEquiv
  have := NumberField.of_ringEquiv _ _ ι'.equivFieldRange.toRingEquiv
  ext x
  rw [globalLayerCohomologyEquiv_apply, globalLayerCohomologyEquiv_apply]
  exact DFunLike.congr_fun
    (NormalLayer.ideleClassCohomologyEquiv_trans_ideleClassCohomologyCongr_eq _ _ _ _ _
      ι.equivFieldRange.symm ι'.equivFieldRange.symm n) x

/-- The inverse of `globalLayerCohomologyEquiv ι` transports a class to the image of `ι` along
`ι` and then reads it on the layer. -/
theorem globalLayerCohomologyEquiv_symm_apply (ι : L →ₐ[K] SeparableClosure K) (n : ℕ)
    [NumberField ι.fieldRange] (y : groupCohomology (ideleClassRep K L) n) :
    (globalLayerCohomologyEquiv ι n).symm y =
      ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).ideleClassCohomologyEquiv
        (fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι)
        (e := (layerGalEquiv ι).trans ι.equivFieldRange.autCongr)
        (coe_autCongr_layerGalEquiv_mk_apply ι) n).symm
        (ideleClassCohomologyCongr ι.equivFieldRange n y) := by
  rw [AddEquiv.symm_apply_eq, globalLayerCohomologyEquiv_apply, AddEquiv.apply_symm_apply,
    ← AddEquiv.trans_apply, ← AlgEquiv.ideleClassCohomologyCongr_trans,
    AlgEquiv.self_trans_symm, AlgEquiv.ideleClassCohomologyCongr_self, AddEquiv.refl_apply]

/-- **Extension of idele classes commutes with the coefficient identifications of the layers**:
for a tower `K ⊆ L ⊆ M` with `L/K` and `M/K` finite Galois and a `K`-embedding
`ι : M →ₐ[K] Kˢ`, an idele class `c` of `L`, extended to `M`, transported to the image of `ι` and
read in the coefficient module of the layer of `M`, is the element of `C_{Kˢ}` that one gets by
transporting `c` to the image of the restriction of `ι` to `L` and reading it in the coefficient
module of the layer of `L`. -/
theorem _root_.AlgHom.coe_ideleClassLevelEquiv_ideleClassEquiv_ideleClassExtension {M : Type}
    [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K M]
    (ι : M →ₐ[K] SeparableClosure K) [NumberField ι.fieldRange]
    [NumberField (ι.comp (IsScalarTower.toAlgHom K L M)).fieldRange]
    (c : IdeleClassGroup (𝓞 L) L) :
    (ideleClassLevelEquiv (fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι)
        (.ofMul (GlobalNumberFields.ideleClassEquiv (ι.equivFieldRange : M ≃+* ι.fieldRange)
          (GlobalNumberFields.ideleClassExtension L M c))) : (globalFormation K).toRep.V) =
      (ideleClassLevelEquiv (fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup
          (ι.comp (IsScalarTower.toAlgHom K L M)))
        (.ofMul (GlobalNumberFields.ideleClassEquiv
          ((ι.comp (IsScalarTower.toAlgHom K L M)).equivFieldRange :
            L ≃+* (ι.comp (IsScalarTower.toAlgHom K L M)).fieldRange) c)) :
        (globalFormation K).toRep.V) := by
  have hle : (ι.comp (IsScalarTower.toAlgHom K L M)).fieldRange ≤ ι.fieldRange := by
    rintro _ ⟨z, rfl⟩
    exact ⟨algebraMap L M z, rfl⟩
  let := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (ι.comp (IsScalarTower.toAlgHom K L M)).fieldRange ι.fieldRange
      (SeparableClosure K) :=
    .of_algebraMap_eq fun _ ↦ (rfl)
  rw [GlobalNumberFields.ideleClassEquiv_ideleClassExtension L M
    (e := ((ι.comp (IsScalarTower.toAlgHom K L M)).equivFieldRange :
      L ≃+* (ι.comp (IsScalarTower.toAlgHom K L M)).fieldRange))
    (f := (ι.equivFieldRange : M ≃+* ι.fieldRange)) c
    fun z ↦ Subtype.ext (by simp [RingHom.algebraMap_toAlgebra])]
  exact coe_ideleClassLevelEquiv_ideleClassExtension _ _ _

/-- **The identification with the cohomology of the layer commutes with inflation**: for a tower
`K ⊆ L ⊆ M` with `L/K` and `M/K` finite Galois and any `K`-embeddings `ι` of `L` and `ι'` of `M`
into `Kˢ`, inflating from the layer of `L` to the layer of `M` corresponds to
`ideleClassInfl K L M`. -/
theorem _root_.AlgHom.ideleClassInfl_globalLayerCohomologyEquiv {M : Type} [Field M]
    [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K M]
    (ι : L →ₐ[K] SeparableClosure K) (ι' : M →ₐ[K] SeparableClosure K) (n : ℕ)
    (x : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).H (globalFormation K) n) :
    ideleClassInfl K L M n (globalLayerCohomologyEquiv ι n x) =
      globalLayerCohomologyEquiv ι' n
        ((LayerRefinement.ofOpenNormal (fixingOpenNormalSubgroup_le_of_isScalarTower (K := K) L M)
          ).cohomologyInfl (globalFormation K) n x) := by
  rw [AlgHom.globalLayerCohomologyEquiv_eq ι (ι'.comp (IsScalarTower.toAlgHom K L M))]
  set j := ι'.comp (IsScalarTower.toAlgHom K L M)
  have := NumberField.of_ringEquiv _ _ j.equivFieldRange.toRingEquiv
  have := NumberField.of_ringEquiv _ _ ι'.equivFieldRange.toRingEquiv
  obtain ⟨y, rfl⟩ := (globalLayerCohomologyEquiv j n).symm.surjective x
  rw [AddEquiv.apply_symm_apply, ← AddEquiv.symm_apply_eq, globalLayerCohomologyEquiv_symm_apply,
    globalLayerCohomologyEquiv_symm_apply]
  refine (NormalLayer.ideleClassCohomologyEquiv_symm_apply _ _ _ _ _).trans ?_
  refine .trans ?_ (congrArg _ (NormalLayer.ideleClassCohomologyEquiv_symm_apply _ _ _ _ _)).symm
  simp only [ideleClassCohomologyCongr_apply, ideleClassInfl_def,
    LayerRefinement.cohomologyInfl_def, groupCohomology.mapIso_hom, ← ModuleCat.comp_apply,
    ← groupCohomology.map_comp]
  refine DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (groupCohomology.map_congr ?_ ?_ n)) y
  · refine MonoidHom.ext fun γ ↦ ?_
    simp only [MonoidHom.comp_apply, MonoidHom.coe_coe, MonoidHom.coe_ofClass,
      MulEquiv.coe_toMonoidHom, MulEquiv.symm_symm, MulEquiv.trans_apply,
      MulEquiv.symm_apply_apply]
    exact AlgHom.restrictNormalHom_layerGalEquiv ι' γ
  · refine LinearMap.ext fun c ↦ Subtype.ext ?_
    simp only [AlgEquiv.autCongr_symm, MulEquiv.symm_symm, MulEquiv.toMonoidHom_trans,
      Rep.res_obj_ρ, Rep.resMap_comp, CategoryTheory.Category.assoc, Rep.hom_comp,
      CategoryTheory.ConcreteCategory.hom_ofHom,
      Representation.IntertwiningMap.comp_toLinearMap, Rep.resMap_hom_toLinearMap,
      LinearEquiv.comp_coe, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
      Representation.IntertwiningMap.coe_toLinearMap, Function.comp_apply,
      LinearEquiv.trans_apply, LayerRefinement.repHom_hom_apply_coe]
    -- The coefficient maps are applied at the types of the representations, which `simp` does not
    -- unify with the types of the equivalences; `rw` does.
    rw [NormalLayer.toIntLinearEquiv_ideleClassLevelEquiv_apply,
      NormalLayer.toIntLinearEquiv_ideleClassLevelEquiv_apply,
      RingEquiv.toIntLinearEquiv_toAdditive_ideleClassEquiv_apply,
      RingEquiv.toIntLinearEquiv_toAdditive_ideleClassEquiv_apply, ideleClassInflHom_hom_apply,
      toMul_ofMul]
    exact AlgHom.coe_ideleClassLevelEquiv_ideleClassEquiv_ideleClassExtension ι' (Additive.toMul c)

/-- **The idele-class cohomology of a finite Galois extension vanishes with that of its layer**:
for `L/K` finite Galois, `Hⁿ(Gal(L/K), C_L)` is trivial exactly when `Hⁿ` of the layer of
`fixingOpenNormalSubgroup K L` in the idele-class formation is. -/
theorem subsingleton_groupCohomology_ideleClassRep_iff_subsingleton_H (n : ℕ) :
    Subsingleton (groupCohomology (ideleClassRep K L) n) ↔
      Subsingleton
        ((NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).H (globalFormation K) n) :=
  (globalLayerCohomologyEquiv IsSepClosed.lift n).subsingleton_congr.symm

end Layer

end TauCeti.ClassFieldTheory
