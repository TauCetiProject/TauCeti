/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Invariant
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisDescent
public import TauCeti.RepresentationTheory.Rep.OfMulDistribMulAction

/-!
# Inflation of the second cohomology of the idele classes

Let `K ⊆ L ⊆ M` be number fields with `L/K` and `M/K` Galois. Restriction `Gal(M/K) → Gal(L/K)` and
extension of idele classes `C_L → C_M` are compatible, and give inflation maps
`Hⁿ(Gal(L/K), C_L) → Hⁿ(Gal(M/K), C_M)`. In degree two, inflation preserves the invariant with
values in `ℚ/ℤ`. So it is injective, and it sends the fundamental class of `L/K` to `[M:L]` times
the fundamental class of `M/K`.

## Main definitions

All in the namespace `TauCeti.ClassFieldTheory`:

* `ideleClassInflHom K L M`: extension of idele classes `C_L → C_M` as a morphism of representations
  of `Gal(M/K)`.
* `ideleClassInfl K L M n`: the inflation map `Hⁿ(Gal(L/K), C_L) → Hⁿ(Gal(M/K), C_M)`.

## Main results

* `ideleClassInfl_self`, `ideleClassInfl_comp`: inflation along `L = L` is the identity, and
  inflation composes in a tower.
* `ideleClassInv_ideleClassInfl`: inflation preserves the invariant.
* `ideleClassInfl_two_injective`: inflation is injective in degree two.
* `ideleClassInfl_ideleClassFundamentalClass`: inflation of the fundamental class of `L/K` is
  `[M:L]` times the fundamental class of `M/K`.

## References

* J. Tate, *Global class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Chapter VII, §11.
* J. S. Milne, *Class Field Theory*, v4.03, Chapter VII, §5, and Chapter VIII, §4.
-/

public section

noncomputable section

open CategoryTheory NumberField TauCeti.GlobalNumberFields
open scoped AdeleGaloisAction

namespace TauCeti.ClassFieldTheory

variable (K L M : Type) [Field K] [Field L] [Field M] [NumberField L] [NumberField M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L]

/-- **The idele classes along a tower of Galois extensions**: for `K ⊆ L ⊆ M`, extension of idele
classes `C_L → C_M` as a morphism of representations of `Gal(M/K)`, which acts on `C_L` through its
restriction to `L`. It is the coefficient map of inflation. -/
def ideleClassInflHom :
    Rep.res (AlgEquiv.restrictNormalHom (K₁ := M) L) (ideleClassRep K L) ⟶ ideleClassRep K M :=
  Rep.mapOfMulDistribMulAction _ (ideleClassExtension L M) fun σ c ↦
    (smul_ideleClassExtension_eq_ideleClassExtension_smul σ c).symm

/-- `ideleClassInflHom` is the morphism of representations given by `ideleClassExtension L M`, which
is equivariant along the restriction `Gal(M/K) → Gal(L/K)`. -/
theorem ideleClassInflHom_def :
    ideleClassInflHom K L M =
      Rep.mapOfMulDistribMulAction (AlgEquiv.restrictNormalHom L) (ideleClassExtension L M)
        fun σ c ↦ (smul_ideleClassExtension_eq_ideleClassExtension_smul σ c).symm :=
  (rfl)

@[simp]
theorem ideleClassInflHom_hom_apply (c : Additive (IdeleClassGroup (𝓞 L) L)) :
    (ideleClassInflHom K L M).hom c = Additive.ofMul (ideleClassExtension L M c.toMul) :=
  Rep.mapOfMulDistribMulAction_hom_apply _ _ _ c

/-- **Inflation of the cohomology of the idele classes**
`Hⁿ(Gal(L/K), C_L) → Hⁿ(Gal(M/K), C_M)` for `K ⊆ L ⊆ M`. -/
def ideleClassInfl (n : ℕ) :
    groupCohomology (ideleClassRep K L) n →+ groupCohomology (ideleClassRep K M) n :=
  (groupCohomology.map (AlgEquiv.restrictNormalHom L)
    (ideleClassInflHom K L M) n).hom.toAddMonoidHom

/-- Inflation is Mathlib's change-of-group map for the restriction `Gal(M/K) → Gal(L/K)` and the
extension of idele classes. -/
theorem ideleClassInfl_apply (n : ℕ) (x : groupCohomology (ideleClassRep K L) n) :
    ideleClassInfl K L M n x =
      groupCohomology.map (AlgEquiv.restrictNormalHom L) (ideleClassInflHom K L M) n x :=
  (rfl)

/-- Inflation along `K ⊆ L ⊆ L` is the identity. -/
@[simp]
theorem ideleClassInfl_self (n : ℕ) : ideleClassInfl K L L n = AddMonoidHom.id _ := by
  ext x
  rw [ideleClassInfl_apply, groupCohomology.map_congr (g := MonoidHom.id Gal(L/K))
    (ψ := 𝟙 (ideleClassRep K L)) (AlgEquiv.restrictNormalHom_id K L) ?_ n, groupCohomology.map_id,
    ModuleCat.id_apply, AddMonoidHom.id_apply]
  refine LinearMap.ext fun c : Additive (IdeleClassGroup (𝓞 L) L) ↦ ?_
  -- The identity morphism of representations is evaluated by definition.
  exact (ideleClassInflHom_hom_apply K L L c).trans <| by
    rw [ideleClassExtension_self, MonoidHom.id_apply, ofMul_toMul]; rfl

/-- **Inflation composes in a tower** `K ⊆ L ⊆ M ⊆ N`. -/
@[simp]
theorem ideleClassInfl_comp [IsGalois K M] (N : Type) [Field N] [NumberField N] [Algebra K N]
    [Algebra L N] [Algebra M N] [IsScalarTower K L N] [IsScalarTower K M N] [IsScalarTower L M N]
    (n : ℕ) :
    (ideleClassInfl K M N n).comp (ideleClassInfl K L M n) = ideleClassInfl K L N n := by
  ext x
  rw [AddMonoidHom.comp_apply, ideleClassInfl_apply, ideleClassInfl_apply, ideleClassInfl_apply,
    ← ModuleCat.comp_apply, ← groupCohomology.map_comp]
  refine DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (groupCohomology.map_congr
    (IsScalarTower.AlgEquiv.restrictNormalHom_comp K L M N).symm ?_ n)) x
  refine LinearMap.ext fun c : Additive (IdeleClassGroup (𝓞 L) L) ↦ ?_
  -- A composite of morphisms is evaluated by evaluating one after the other, by definition.
  refine ((congrArg (ideleClassInflHom K M N).hom (ideleClassInflHom_hom_apply K L M c)).trans
    (ideleClassInflHom_hom_apply K M N _)).trans
      (Eq.trans ?_ (ideleClassInflHom_hom_apply K L N c).symm)
  rw [← ideleClassExtension_comp L M N, toMul_ofMul, MonoidHom.comp_apply]

variable [NumberField K] [IsGalois K M]

variable {K L M}

omit [IsGalois K M] in
/-- Inflation of idele-class cohomology along `K ⊆ L ⊆ M` is inflation along a refinement of layers
of the idele-class formation, when `L` and `M` are read on the fixed fields of the two layers. -/
private theorem ideleClassCohomologyEquiv_symm_ideleClassInfl
    {old new : NormalLayer (AbsoluteGaloisGroup K)} (T : LayerRefinement old new)
    {E E' : IntermediateField K (SeparableClosure K)} [NumberField E] [NumberField E']
    (hE : IntermediateField.fixedField old.top.toSubgroup = E)
    (hE' : IntermediateField.fixedField new.top.toSubgroup = E')
    {e : old.Gal ≃* Gal(E/K)} {e' : new.Gal ≃* Gal(E'/K)}
    (he : ∀ (u : old.ground) (x : E),
      ((e u x : E) : SeparableClosure K) = (u : AbsoluteGaloisGroup K) x)
    (he' : ∀ (u : new.ground) (x : E'),
      ((e' u x : E') : SeparableClosure K) = (u : AbsoluteGaloisGroup K) x)
    (φ : L ≃ₐ[K] E) (φ' : M ≃ₐ[K] E')
    (hφ : ∀ x : L, (φ' (algebraMap L M x) : SeparableClosure K) = φ x) (n : ℕ)
    (x : groupCohomology (ideleClassRep K L) n) :
    (new.ideleClassCohomologyEquiv hE' he' n).symm
        (ideleClassCohomologyCongr φ' n (ideleClassInfl K L M n x)) =
      T.cohomologyInfl (globalFormation K) n
        ((old.ideleClassCohomologyEquiv hE he n).symm (ideleClassCohomologyCongr φ n x)) := by
  have hle : E ≤ E' := fun z hz ↦ by
    have : (φ' (algebraMap L M (φ.symm ⟨z, hz⟩)) : SeparableClosure K) = z := by
      rw [hφ, AlgEquiv.apply_symm_apply]
    exact this ▸ (φ' _).property
  algebraize [(IntermediateField.inclusion hle).toRingHom]
  have : IsScalarTower E E' (SeparableClosure K) := .of_algebraMap_eq fun _ ↦ rfl
  rw [NormalLayer.ideleClassCohomologyEquiv_symm_apply,
    NormalLayer.ideleClassCohomologyEquiv_symm_apply, ideleClassCohomologyCongr_apply,
    ideleClassCohomologyCongr_apply, LayerRefinement.cohomologyInfl_def]
  simp only [groupCohomology.mapIso_hom]
  -- Both sides are now change-of-group maps, for two pairs that are compared below.
  rw [ideleClassInfl_apply]
  simp only [← ModuleCat.comp_apply, ← groupCohomology.map_comp]
  refine DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (groupCohomology.map_congr ?_ ?_ n)) x
  · refine MonoidHom.ext fun γ ↦ ?_
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective γ
    -- Evaluate the composites of homomorphisms at the class of `u`.
    change AlgEquiv.restrictNormalHom L (φ'.autCongr.symm (e' u)) = φ.autCongr.symm (e (T.galHom u))
    rw [LayerRefinement.galHom_mk]
    ext y
    refine φ.injective (Subtype.ext ?_)
    have h := AlgEquiv.restrictNormal_commutes (φ'.autCongr.symm (e' u)) L y
    rw [← hφ]
    refine (congrArg (fun z ↦ (φ' z : SeparableClosure K)) h).trans ?_
    simp [AlgEquiv.autCongr_symm, AlgEquiv.autCongr_apply, he, he', hφ]
  · refine LinearMap.ext fun c ↦ Subtype.ext ?_
    -- The carrier of the restricted representation is `Additive C_L` by definition.
    change Additive (IdeleClassGroup (𝓞 L) L) at c
    induction c using Additive.rec with | ofMul c => ?_
    have h := ideleClassEquiv_ideleClassExtension L M (e := (φ : L ≃+* E)) (f := (φ' : M ≃+* E'))
      (K' := E) (L' := E') (fun x ↦ Subtype.ext (hφ x)) c
    -- Evaluate the composite of coefficient maps on the left at the idele class `c`.
    refine (congrArg (fun y : Additive (IdeleClassGroup (𝓞 M) M) ↦
      (ideleClassLevelEquiv hE' (.ofMul (ideleClassEquiv (φ' : M ≃+* E') y.toMul)) :
        (globalFormation K).toRep.V)) (ideleClassInflHom_hom_apply K L M (.ofMul c))).trans ?_
    rw [toMul_ofMul, toMul_ofMul, h, coe_ideleClassLevelEquiv_ideleClassExtension hE hE']
    exact (T.repHom_hom_apply_coe _ _).symm

/-- **Inflation of idele classes is inflation in the idele-class formation**: for `K ⊆ L ⊆ M`, read
through `globalLayerCohomologyEquiv` for an embedding of `M` into `Kˢ` and its restriction to `L`,
`ideleClassInfl` is the inflation from the layer of `L/K` to the layer of `M/K`. -/
theorem globalLayerCohomologyEquiv_symm_ideleClassInfl (ι : M →ₐ[K] SeparableClosure K) (n : ℕ)
    (x : groupCohomology (ideleClassRep K L) n) :
    (globalLayerCohomologyEquiv ι n).symm (ideleClassInfl K L M n x) =
      (LayerRefinement.ofOpenNormal
          (fixingOpenNormalSubgroup_le_of_isScalarTower K L M)).cohomologyInfl (globalFormation K) n
        ((globalLayerCohomologyEquiv (ι.comp (IsScalarTower.toAlgHom K L M)) n).symm x) := by
  let ι' : L →ₐ[K] SeparableClosure K := ι.comp (IsScalarTower.toAlgHom K L M)
  have := NumberField.of_ringEquiv _ _ ι.equivFieldRange.toRingEquiv
  have := NumberField.of_ringEquiv _ _ ι'.equivFieldRange.toRingEquiv
  rw [globalLayerCohomologyEquiv_symm_apply ι, globalLayerCohomologyEquiv_symm_apply ι']
  exact ideleClassCohomologyEquiv_symm_ideleClassInfl _ _ _ _ _ ι'.equivFieldRange
    ι.equivFieldRange (fun _ ↦ rfl) n x

/-- **Inflation preserves the invariant of a class of `H²(Gal(L/K), C_L)`.** -/
@[simp]
theorem ideleClassInv_ideleClassInfl (x : groupCohomology (ideleClassRep K L) 2) :
    ideleClassInv K M (ideleClassInfl K L M 2 x) = ideleClassInv K L x := by
  let ι : M →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let ι' : L →ₐ[K] SeparableClosure K := ι.comp (IsScalarTower.toAlgHom K L M)
  rw [← (globalLayerCohomologyEquiv ι 2).apply_symm_apply (ideleClassInfl K L M 2 x),
    AlgHom.ideleClassInv_globalLayerCohomologyEquiv,
    globalLayerCohomologyEquiv_symm_ideleClassInfl ι, ← globalClassFormation_inv,
    ClassFormation.inv_infl, globalClassFormation_inv,
    ← AlgHom.ideleClassInv_globalLayerCohomologyEquiv ι', AddEquiv.apply_symm_apply]

variable (K L M)

omit [NumberField K] in
/-- **Inflation `H²(Gal(L/K), C_L) → H²(Gal(M/K), C_M)` is injective.** -/
theorem ideleClassInfl_two_injective : Function.Injective (ideleClassInfl K L M 2) := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := .of_tower ℚ L K
  intro x y h
  refine ideleClassInv_injective K L ?_
  rw [← ideleClassInv_ideleClassInfl (M := M), h, ideleClassInv_ideleClassInfl]

/-- **Inflation of the fundamental class**: the inflation to `M` of the fundamental class of `L/K`
is `[M:L]` times the fundamental class of `M/K`. -/
@[simp]
theorem ideleClassInfl_ideleClassFundamentalClass :
    ideleClassInfl K L M 2 (ideleClassFundamentalClass K L) =
      Module.finrank L M • ideleClassFundamentalClass K M := by
  refine ideleClassInv_injective K M ?_
  rw [ideleClassInv_ideleClassInfl, map_nsmul, ideleClassInv_ideleClassFundamentalClass,
    ideleClassInv_ideleClassFundamentalClass]
  have := FiniteDimensional.right K L M
  exact (AddCircle.nsmul_coe_period_div_of_mul_eq (1 : ℚ) (Module.finrank_mul_finrank K L M)
    Module.finrank_pos).symm

end TauCeti.ClassFieldTheory
