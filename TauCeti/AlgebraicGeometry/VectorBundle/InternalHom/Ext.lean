/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Modules.Linear
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.ShortExact
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import TauCeti.AlgebraicGeometry.Cohomology.Flasque
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Extension groups out of a vector bundle

Let `E` be a finite locally free sheaf and `G` a sheaf of modules on a scheme `X`. Since
`𝓗om(E, -)` is exact and preserves injectives, the extensions of `E` by `G` are classified by the
first cohomology of the internal Hom:

`Ext¹(E, G) ≅ H¹(X, 𝓗om(E, G))`.

The isomorphism sends the class of an extension `0 ⟶ G ⟶ F ⟶ E ⟶ 0` to the obstruction
`δ(𝟙 E)` to a splitting, for the connecting map `δ` of
`0 ⟶ 𝓗om(E, G) ⟶ 𝓗om(E, F) ⟶ 𝓗om(E, E) ⟶ 0`.

In every degree, dimension shifting shows that `Extⁿ(E, G)` and `Hⁿ(X, 𝓗om(E, G))` are isomorphic.
Hence the higher extension groups of `E` by a quasi-coherent sheaf vanish on an affine scheme, and
by the projection formula so do those of `E` by the direct image of a quasi-coherent sheaf along an
affine morphism from an affine scheme.

## Main results

* `AlgebraicGeometry.Scheme.Modules.extOneAddEquivCohomologyIhom`: the additive equivalence
  `Ext¹(E, G) ≃ H¹(X, 𝓗om(E, G))`, for any scheme `X`.
* `AlgebraicGeometry.Scheme.Modules.extOneAddEquivCohomologyIhom_mk₀_comp_extClass`: it is
  compatible with connecting maps, and determined by this.
* `AlgebraicGeometry.Scheme.Modules.cohomologyMap_ihom_map_extOneAddEquivCohomologyIhom` and
  `AlgebraicGeometry.Scheme.Modules.cohomologyMap_pre_app_extOneAddEquivCohomologyIhom`: it is
  natural in `G` and in `E`.
* `AlgebraicGeometry.Scheme.Modules.extOneLinearEquivCohomologyIhom`: the same equivalence is
  `R`-linear for a scheme over `R`.
* `AlgebraicGeometry.Scheme.Modules.nonempty_extAddEquivCohomologyIhom`: `Extⁿ(E, G)` and
  `Hⁿ(X, 𝓗om(E, G))` are isomorphic for every `n`. In particular one vanishes if and only if the
  other does (`AlgebraicGeometry.Scheme.Modules.subsingleton_ext_iff_subsingleton_cohomology_ihom`).
* `AlgebraicGeometry.Scheme.Modules.subsingleton_ext_succ_of_isAffine` and
  `AlgebraicGeometry.Scheme.Modules.subsingleton_ext_pushforward_succ_of_isAffine`: the vanishing of
  higher extension groups on an affine scheme, and into direct images from an affine scheme.
* `AlgebraicGeometry.Scheme.Modules.exists_mono_isQuasicoherent_subsingleton_ext`: on a
  quasi-compact scheme with affine diagonal, every quasi-coherent sheaf embeds into a quasi-coherent
  sheaf `J` with `Extⁿ⁺¹(V, J) = 0` for all finite locally free `V`. In particular `J` has no
  cohomology in positive degrees
  (`AlgebraicGeometry.Scheme.Modules.exists_mono_isQuasicoherent_subsingleton_cohomology`), the step
  of a dimension-shifting argument.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Chapter III, Propositions 6.3 and 6.7.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Abelian TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Scheme.Modules

universe w u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules) [E.IsLocallyFree] [E.IsFiniteType] [HasExt.{w} X.Modules]

section Connecting

variable {S : ShortComplex X.Modules} (hS : S.ShortExact)

/-- The connecting map `Hom(E, S.X₃) → Ext¹(E, S.X₁)`, as an additive map. -/
private def extδ : (E ⟶ S.X₃) →+ Ext.{w} E S.X₁ 1 :=
  (hS.extClass.postcomp E (zero_add 1)).comp Ext.addEquiv₀.symm.toAddMonoidHom

omit [E.IsLocallyFree] [E.IsFiniteType] in
private theorem extδ_apply (a : E ⟶ S.X₃) :
    extδ.{w} E hS a = (Ext.mk₀ a).comp hS.extClass (zero_add 1) := by
  simp [extδ]

omit [HasExt.{w} X.Modules] in
/-- The connecting map `Hom(E, S.X₃) ≃ H⁰(X, 𝓗om(E, S.X₃)) → H¹(X, 𝓗om(E, S.X₁))`. -/
private def ihomδ : (E ⟶ S.X₃) →+ Cohomology ((ihom E).obj S.X₁) 1 :=
  (cohomologyδ (shortExact_map_ihom E hS) 0 1 rfl).comp
    (homAddEquivCohomologyZeroIhom E S.X₃).toAddMonoidHom

omit [HasExt.{w} X.Modules] in
private theorem ihomδ_apply (a : E ⟶ S.X₃) : ihomδ E hS a =
    cohomologyδ (shortExact_map_ihom E hS) 0 1 rfl (homAddEquivCohomologyZeroIhom E S.X₃ a) :=
  rfl

private theorem ker_extδ_eq_ker_ihomδ : (extδ.{w} E hS).ker = (ihomδ E hS).ker := by
  ext a
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, ihomδ_apply, extδ_apply]
  refine (hS.mk₀_comp_extClass_eq_zero_iff a).trans (.trans ?_
    (exact_cohomologyMap_cohomologyδ (shortExact_map_ihom E hS) 0 1 rfl _).symm)
  refine .trans ?_ (homAddEquivCohomologyZeroIhom E S.X₂).surjective.exists.symm
  refine exists_congr fun b ↦
    (homAddEquivCohomologyZeroIhom E S.X₃).injective.eq_iff.symm.trans
    (Eq.congr_left (cohomologyMap_ihom_map_homAddEquivCohomologyZeroIhom b S.g).symm)

omit [E.IsLocallyFree] [E.IsFiniteType] in
private theorem extδ_surjective [Injective S.X₂] : Function.Surjective (extδ.{w} E hS) :=
  have := Ext.subsingleton_of_injective.{w} E S.X₂ 0
  fun x ↦ (hS.exists_mk₀_comp_extClass_eq x).imp fun a ha ↦ (extδ_apply E hS a).trans ha

omit [HasExt.{w} X.Modules] in
variable (S) in
private theorem isFlasque_map_ihom_X₂ [Injective S.X₂] :
    (S.map (ihom E)).X₂.presheaf.IsFlasque := by
  rw [ShortComplex.map_X₂]
  infer_instance

omit [HasExt.{w} X.Modules] in
private theorem ihomδ_surjective [Injective S.X₂] : Function.Surjective (ihomδ E hS) := by
  have := isFlasque_map_ihom_X₂ E S
  exact (cohomologyδ_surjective_of_isFlasque (shortExact_map_ihom E hS) 0 1 rfl).comp
    (homAddEquivCohomologyZeroIhom E S.X₃).surjective

end Connecting

/-- **Extensions of a vector bundle.** For a finite locally free sheaf `E` and any sheaf of modules
`G` on a scheme `X`, the additive equivalence `Ext¹(E, G) ≃ H¹(X, 𝓗om(E, G))`. It sends the class of
an extension to the image of `𝟙 E` under the connecting map
(`extOneAddEquivCohomologyIhom_extClass`). -/
def extOneAddEquivCohomologyIhom (G : X.Modules) :
    Ext.{w} E G 1 ≃+ Cohomology ((ihom E).obj G) 1 :=
  have hS := TauCeti.injectiveCokernelSequence_shortExact G
  (QuotientAddGroup.liftEquiv _ (extδ_surjective E hS) rfl).symm.trans
    (QuotientAddGroup.liftEquiv _ (ihomδ_surjective E hS) (ker_extδ_eq_ker_ihomδ E hS))

private theorem extOneAddEquivCohomologyIhom_extδ (G : X.Modules)
    (a : E ⟶ (TauCeti.injectiveCokernelSequence G).X₃) :
    extOneAddEquivCohomologyIhom E G
        (extδ.{w} E (TauCeti.injectiveCokernelSequence_shortExact G) a) =
      ihomδ E (TauCeti.injectiveCokernelSequence_shortExact G) a := by
  have hS := TauCeti.injectiveCokernelSequence_shortExact G
  have h : (QuotientAddGroup.liftEquiv _ (extδ_surjective.{w} E hS) rfl).symm (extδ E hS a) =
      QuotientAddGroup.mk a := by
    rw [AddEquiv.symm_apply_eq, QuotientAddGroup.liftEquiv_mk]
  rw [extOneAddEquivCohomologyIhom, AddEquiv.trans_apply, h, QuotientAddGroup.liftEquiv_mk]

/-- The equivalence `Ext¹(E, -) ≃ H¹(X, 𝓗om(E, -))` on the image of the connecting map of a short
exact sequence, after a change of coefficients `g : S.X₁ ⟶ G`. This combines naturality in the
coefficients with the comparison of connecting maps, which follow by taking `S` to be an injective
embedding and `g` to be the identity. -/
private theorem extOneAddEquivCohomologyIhom_comp_extClass_comp {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (a : E ⟶ S.X₃) {G : X.Modules} (g : S.X₁ ⟶ G) :
    extOneAddEquivCohomologyIhom E G
        (((Ext.mk₀.{w} a).comp hS.extClass (zero_add 1)).comp (Ext.mk₀ g) (add_zero 1)) =
      cohomologyMap ((ihom E).map g) 1
        (cohomologyδ (shortExact_map_ihom E hS) 0 1 rfl
          (homAddEquivCohomologyZeroIhom E S.X₃ a)) := by
  have := hS.mono_f
  have := hS.epi_g
  have hT := TauCeti.injectiveCokernelSequence_shortExact G
  -- `S` maps to the injective embedding of `G`, by `g` on `S.X₁`
  let b : S.X₂ ⟶ Injective.under G := Injective.factorThru (g ≫ Injective.ι G) S.f
  have hb : S.f ≫ b = g ≫ Injective.ι G := Injective.comp_factorThru _ _
  let φ : S ⟶ TauCeti.injectiveCokernelSequence G :=
    ShortComplex.homMk g b (hS.exact.desc (b ≫ cokernel.π _) (by simp [reassoc_of% hb]))
      (by simp [hb]) (by simp)
  -- so the pushout along `g` of the class of `S` is the pullback along `φ.τ₃` of the class of that
  -- embedding
  have h₁ : hS.extClass.comp (Ext.mk₀.{w} g) (add_zero 1) =
      (Ext.mk₀ φ.τ₃).comp hT.extClass (zero_add 1) := hS.extClass_naturality hT φ
  rw [Ext.comp_assoc_of_third_deg_zero, h₁, Ext.mk₀_comp_mk₀_assoc, ← extδ_apply,
    extOneAddEquivCohomologyIhom_extδ, ihomδ_apply,
    ← cohomologyMap_ihom_map_homAddEquivCohomologyZeroIhom]
  exact (cohomologyδ_naturality (shortExact_map_ihom E hS) (shortExact_map_ihom E hT)
    ((ihom E).mapShortComplex.map φ) 0 1 rfl (homAddEquivCohomologyZeroIhom E S.X₃ a)).symm

/-- **The connecting maps agree.** For a short exact sequence `0 → S.X₁ → S.X₂ → S.X₃ → 0`, the
equivalence `Ext¹(E, S.X₁) ≃ H¹(X, 𝓗om(E, S.X₁))` carries the connecting map of `Hom(E, -)` to the
connecting map of the sequence `0 → 𝓗om(E, S.X₁) → 𝓗om(E, S.X₂) → 𝓗om(E, S.X₃) → 0`. -/
@[simp]
theorem extOneAddEquivCohomologyIhom_mk₀_comp_extClass {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (a : E ⟶ S.X₃) :
    extOneAddEquivCohomologyIhom E S.X₁ ((Ext.mk₀.{w} a).comp hS.extClass (zero_add 1)) =
      cohomologyδ (shortExact_map_ihom E hS) 0 1 rfl (homAddEquivCohomologyZeroIhom E S.X₃ a) := by
  have h := extOneAddEquivCohomologyIhom_comp_extClass_comp E hS a (𝟙 _)
  rwa [Ext.comp_mk₀_id, CategoryTheory.Functor.map_id, cohomologyMap_id, AddMonoidHom.id_apply] at h

/-- The equivalence `Ext¹(E, G) ≃ H¹(X, 𝓗om(E, G))` is natural in `G`: the map induced by
`𝓗om(E, g)` corresponds to composition with `g : G ⟶ G'`. -/
@[simp]
theorem cohomologyMap_ihom_map_extOneAddEquivCohomologyIhom {G G' : X.Modules}
    (x : Ext.{w} E G 1) (g : G ⟶ G') :
    cohomologyMap ((ihom E).map g) 1 (extOneAddEquivCohomologyIhom E G x) =
      extOneAddEquivCohomologyIhom E G' (x.comp (Ext.mk₀ g) (add_zero 1)) := by
  have hS := TauCeti.injectiveCokernelSequence_shortExact G
  obtain ⟨a, rfl⟩ := extδ_surjective.{w} E hS x
  rw [extδ_apply, extOneAddEquivCohomologyIhom_comp_extClass_comp E hS a g]
  exact congrArg _ (extOneAddEquivCohomologyIhom_mk₀_comp_extClass E hS a)

variable {E} in
/-- The equivalence `Ext¹(E, G) ≃ H¹(X, 𝓗om(E, G))` is natural in `E`: the map induced by
`𝓗om(e, G)` corresponds to precomposition with `e : E' ⟶ E`. -/
@[simp]
theorem cohomologyMap_pre_app_extOneAddEquivCohomologyIhom {E' : X.Modules} [E'.IsLocallyFree]
    [E'.IsFiniteType] (e : E' ⟶ E) {G : X.Modules} (x : Ext.{w} E G 1) :
    cohomologyMap ((pre e).app G) 1 (extOneAddEquivCohomologyIhom E G x) =
      extOneAddEquivCohomologyIhom E' G ((Ext.mk₀ e).comp x (zero_add 1)) := by
  have hS := TauCeti.injectiveCokernelSequence_shortExact G
  obtain ⟨a, rfl⟩ := extδ_surjective.{w} E hS x
  rw [extδ_apply, Ext.mk₀_comp_mk₀_assoc]
  refine (congrArg _ (extOneAddEquivCohomologyIhom_mk₀_comp_extClass E hS a)).trans
    (.trans ?_ (extOneAddEquivCohomologyIhom_mk₀_comp_extClass E' hS (e ≫ a)).symm)
  rw [← cohomologyMap_pre_app_homAddEquivCohomologyZeroIhom]
  exact cohomologyδ_naturality (shortExact_map_ihom E hS) (shortExact_map_ihom E' hS)
    (ShortComplex.mapNatTrans _ (pre e)) 0 1 rfl _

/-- The class of an extension `0 → G → F → E → 0` corresponds to the image of `𝟙 E` under the
connecting map of `0 → 𝓗om(E, G) → 𝓗om(E, F) → 𝓗om(E, E) → 0`. -/
theorem extOneAddEquivCohomologyIhom_extClass {G F : X.Modules} {f : G ⟶ F} {g : F ⟶ E}
    {w : f ≫ g = 0} (hS : (ShortComplex.mk f g w).ShortExact) :
    extOneAddEquivCohomologyIhom E G hS.extClass =
      cohomologyδ (shortExact_map_ihom E hS) 0 1 rfl (homAddEquivCohomologyZeroIhom E E (𝟙 E)) := by
  simpa using extOneAddEquivCohomologyIhom_mk₀_comp_extClass E hS (𝟙 E)

/-- **Ext out of a vector bundle and cohomology of the internal Hom.** For a finite locally free
sheaf `E` and any sheaf of modules `G` on a scheme `X`, the groups `Extⁿ(E, G)` and
`Hⁿ(X, 𝓗om(E, G))` are isomorphic for every `n`. For `n = 1` see `extOneAddEquivCohomologyIhom`,
which specifies an isomorphism. -/
theorem nonempty_extAddEquivCohomologyIhom (G : X.Modules) (n : ℕ) :
    Nonempty (Ext.{w} E G n ≃+ Cohomology ((ihom E).obj G) n) := by
  induction n generalizing G with
  | zero => exact ⟨Ext.addEquiv₀.trans (homAddEquivCohomologyZeroIhom E G)⟩
  | succ n ih =>
    obtain _ | n := n
    · exact ⟨extOneAddEquivCohomologyIhom E G⟩
    -- Shift dimensions along an injective embedding of `G`, whose image under `𝓗om(E, -)` is
    -- again injective.
    have hS := TauCeti.injectiveCokernelSequence_shortExact G
    have hE := shortExact_map_ihom E hS
    have := isFlasque_map_ihom_X₂ E (TauCeti.injectiveCokernelSequence G)
    obtain ⟨e⟩ := ih (TauCeti.injectiveCokernelSequence G).X₃
    exact ⟨(AddEquiv.ofBijective _ (hS.extClass_postcomp_bijective_of_injective E rfl)).symm.trans
      (e.trans (AddEquiv.ofBijective _ ⟨cohomologyδ_injective_of_isFlasque hE n,
        cohomologyδ_surjective_of_isFlasque hE (n + 1) (n + 2) rfl⟩))⟩

/-- For a finite locally free sheaf `E` and any sheaf of modules `G` on a scheme `X`, the group
`Extⁿ(E, G)` vanishes if and only if `Hⁿ(X, 𝓗om(E, G))` does. -/
theorem subsingleton_ext_iff_subsingleton_cohomology_ihom (G : X.Modules) (n : ℕ) :
    Subsingleton (Ext.{w} E G n) ↔ Subsingleton (Cohomology ((ihom E).obj G) n) :=
  let ⟨e⟩ := nonempty_extAddEquivCohomologyIhom E G n
  e.toEquiv.subsingleton_congr

/-- On an affine scheme, the groups `Extⁿ⁺¹(E, G)` out of a finite locally free sheaf `E` vanish for
quasi-coherent `G`. -/
theorem subsingleton_ext_succ_of_isAffine [IsAffine X] (G : X.Modules) [G.IsQuasicoherent]
    (n : ℕ) : Subsingleton (Ext.{w} E G (n + 1)) := by
  have : ((ihom E).obj G).IsQuasicoherent :=
    _root_.SheafOfModules.isQuasicoherent_ihom_of_isLocallyFree (R := X.sheaf) E G
  exact (subsingleton_ext_iff_subsingleton_cohomology_ihom E G _).2
    (subsingleton_cohomology_succ_of_isAffine _ n)

/-- Let `f : U ⟶ X` be an affine morphism with affine source. The groups `Extⁿ⁺¹(E, f_* G)` out of a
finite locally free sheaf `E` on `X` vanish for every quasi-coherent sheaf `G` on `U`. -/
theorem subsingleton_ext_pushforward_succ_of_isAffine {U : Scheme.{u}} (f : U ⟶ X) [IsAffineHom f]
    [IsAffine U] (G : U.Modules) [G.IsQuasicoherent] (n : ℕ) :
    Subsingleton (Ext.{w} E ((pushforward f).obj G) (n + 1)) := by
  -- `𝓗om(E, f_* G) ≅ E^∨ ⊗ f_* G ≅ f_* (f^* E^∨ ⊗ G)`, and `f_*` preserves cohomology
  let D := FiniteLocallyFreeSheaf.dual ⟨E,
    E.isFiniteLocallyFree_iff_isLocallyFree_and_isFiniteType.2 ⟨inferInstance, inferInstance⟩⟩
  let D' := (FiniteLocallyFreeSheaf.pullback f).obj D
  let e : (ihom E).obj ((pushforward f).obj G) ≅ (pushforward f).obj (D'.obj ⊗ G) :=
    ((asIso (TauCeti.dualTensorIhom E)).app _).symm ≪≫
      (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso f D).app G
  rw [subsingleton_ext_iff_subsingleton_cohomology_ihom, subsingleton_cohomology_congr e]
  exact (f.cohomologyPushforwardIsoOfIsAffineHom _
    (n + 1)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.2
      (subsingleton_cohomology_succ_of_isAffine _ n)

/-- On a quasi-compact scheme with affine diagonal, every quasi-coherent sheaf `F` embeds into a
quasi-coherent sheaf `J` such that `Extⁿ⁺¹(V, J) = 0` for every finite locally free sheaf `V`,
namely the direct sum of the direct images of the restrictions of `F` to the members of a finite
affine open cover. -/
theorem exists_mono_isQuasicoherent_subsingleton_ext [CompactSpace X]
    [IsAffineHom (pullback.diagonal (terminal.from X))] (F : X.Modules) [F.IsQuasicoherent] :
    ∃ (J : X.Modules) (i : F ⟶ J), J.IsQuasicoherent ∧ Mono i ∧
      ∀ V, isFiniteLocallyFree X V → ∀ n, Subsingleton (Ext.{w} V J (n + 1)) := by
  let 𝒰 := X.affineCover.finiteSubcover
  let U (i : 𝒰.I₀) : X.Opens := (𝒰.f i).opensRange
  have hU (i : 𝒰.I₀) : IsAffineOpen (U i) := isAffineOpen_opensRange (𝒰.f i)
  have (i : 𝒰.I₀) : IsAffineHom (U i).ι := (hU i).isAffineHom_ι
  have (i : 𝒰.I₀) : IsAffine (U i).toScheme := hU i
  have (i : 𝒰.I₀) := isQuasicoherent_restrictFunctor (U i).ι F
  let G (i : 𝒰.I₀) : X.Modules := (pushforward (U i).ι).obj ((restrictFunctor (U i).ι).obj F)
  have hG (i : 𝒰.I₀) : (G i).IsQuasicoherent := inferInstance
  refine ⟨⨁ G, _, isQuasicoherent_of_isColimit (K := Discrete.functor G) (fun j ↦ hG j.as)
    (biproduct.isColimit G),
    mono_biproduct_lift_restrictAdjunction_unit U 𝒰.iSup_opensRange F, fun V hV n ↦ ?_⟩
  obtain ⟨_, _⟩ := V.isFiniteLocallyFree_iff_isLocallyFree_and_isFiniteType.1 hV
  have (i : 𝒰.I₀) : Subsingleton (Ext.{w} V (G i) (n + 1)) :=
    subsingleton_ext_pushforward_succ_of_isAffine V (U i).ι _ n
  have := Fintype.ofFinite 𝒰.I₀
  exact (Ext.addEquivBiproduct V (biproduct.isBilimit G) (n + 1)).toEquiv.subsingleton

omit [HasExt.{w} X.Modules] in
/-- Every quasi-coherent sheaf `M` on a quasi-compact scheme with affine diagonal embeds into a
quasi-coherent sheaf with no cohomology in positive degrees. This is the case `V = 𝒪_X` of
`exists_mono_isQuasicoherent_subsingleton_ext`. -/
lemma exists_mono_isQuasicoherent_subsingleton_cohomology [CompactSpace X]
    [IsAffineHom (pullback.diagonal (terminal.from X))] (M : X.Modules) [M.IsQuasicoherent] :
    ∃ (I : X.Modules) (i : M ⟶ I), I.IsQuasicoherent ∧ Mono i ∧
      ∀ k, Subsingleton (Cohomology I (k + 1)) := by
  let := HasExt.standard X.Modules
  obtain ⟨I, i, hI, hi, h⟩ := exists_mono_isQuasicoherent_subsingleton_ext M
  refine ⟨I, i, hI, hi, fun k ↦ ?_⟩
  have h𝒪 : isFiniteLocallyFree X (𝟙_ X.Modules) :=
    isInvertible_le_isFiniteLocallyFree X _ (SheafOfModules.isInvertible_tensorUnit X)
  obtain ⟨_, _⟩ := (𝟙_ X.Modules).isFiniteLocallyFree_iff_isLocallyFree_and_isFiniteType.1 h𝒪
  let e : I ≅ (ihom (𝟙_ X.Modules)).obj I := unitNatIso.app I
  exact (subsingleton_cohomology_congr e _).2
    ((subsingleton_ext_iff_subsingleton_cohomology_ihom (𝟙_ X.Modules) I _).1 (h _ h𝒪 k))

section Linear

variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))]

/-- For a scheme over `R`, the identification `Ext¹(E, G) ≃ H¹(X, 𝓗om(E, G))` is `R`-linear. -/
def extOneLinearEquivCohomologyIhom (G : X.Modules) :
    Ext.{w} E G 1 ≃ₗ[R] Cohomology ((ihom E).obj G) 1 where
  __ := extOneAddEquivCohomologyIhom E G
  map_smul' r x := by
    -- every class is a connecting image, and both connecting maps are `R`-linear
    have hS := TauCeti.injectiveCokernelSequence_shortExact G
    obtain ⟨a, rfl⟩ := extδ_surjective.{w} E hS x
    have h : r • extδ.{w} E hS a = extδ E hS (r • a) := by
      rw [extδ_apply, extδ_apply, Ext.mk₀_smul, Ext.smul_comp]
    refine (congrArg _ h).trans ((extOneAddEquivCohomologyIhom_extδ E G (r • a)).trans
      (.trans ?_ (congrArg (r • ·) (extOneAddEquivCohomologyIhom_extδ E G a)).symm))
    rw [ihomδ_apply, ihomδ_apply, ← homLinearEquivCohomologyZeroIhom_apply R,
      ← homLinearEquivCohomologyZeroIhom_apply R, _root_.map_smul,
      ← cohomologyδBaseLinear_apply R X (shortExact_map_ihom E hS) 0 1 rfl,
      ← cohomologyδBaseLinear_apply R X (shortExact_map_ihom E hS) 0 1 rfl]
    exact (cohomologyδBaseLinear R X (shortExact_map_ihom E hS) 0 1 rfl).map_smul r _

/-- The linear equivalence `Ext¹(E, G) ≃ H¹(X, 𝓗om(E, G))` is the additive one. -/
@[simp]
theorem extOneLinearEquivCohomologyIhom_apply (G : X.Modules) (x : Ext.{w} E G 1) :
    extOneLinearEquivCohomologyIhom E R G x = extOneAddEquivCohomologyIhom E G x :=
  (rfl)

end Linear

end AlgebraicGeometry.Scheme.Modules
