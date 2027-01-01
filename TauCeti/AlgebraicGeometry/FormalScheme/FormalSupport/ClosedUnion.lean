/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport.Devissage
public import Mathlib.GroupTheory.QuotientGroup.Defs
import TauCeti.CategoryTheory.GrothendieckGroup.EulerCharacteristic

/-!
# `K′₀` of a union of two closed formal subschemes

Let `X` be a noetherian formal scheme which is the union of two closed formal subschemes
`X₁ = V(𝒥₁)` and `X₂ = V(𝒥₂)`, with closed immersions `i₁` and `i₂` into `X`, and let
`X₁₂ = V(𝒥₁ ⊔ 𝒥₂)` be their intersection. Inverse image of coherent modules along `i₁` is not exact.
But if `E' ⟶ E` is a monomorphism of coherent modules on `X`, then the kernel of `i₁^* E' ⟶ i₁^* E`
is formally supported on `X₁₂`, so by dévissage its class comes from `K′₀(X₁₂)`. Hence
`[E] ↦ ([i₁^* E], [i₂^* E])` is additive modulo the images of `K′₀(X₁₂)`, and it induces an
isomorphism

`K′₀(X) ⧸ K′₀(X₁₂) ≃+ K′₀(X₁) ⧸ K′₀(X₁₂) × K′₀(X₂) ⧸ K′₀(X₁₂)`

with inverse `(y₁, y₂) ↦ i₁_* y₁ + i₂_* y₂` (`TauCeti.FormalScheme.cohK0CokerUnionEquiv`). The
quotients are the cokernels `TauCeti.FormalScheme.CohK0Coker` of the direct images, which need not
be injective: for the node `X = Spf k⟦x, y⟧/(xy)` with its two branches, `X₁₂` is a point, and its
class `[k]` vanishes in `K′₀(Spf k⟦x⟧)`, by the exact sequence `0 → k⟦x⟧ → k⟦x⟧ → k → 0`.

The isomorphism is natural for flat morphisms `g : X' ⟶ X` which restrict to flat morphisms of the
two components, if modules formally supported on the inverse image of `X₁₂` are formally supported
on `X'₁₂`, for instance if `X'₁₂` contains the inverse image of `X₁₂`
(`TauCeti.FormalScheme.cohK0CokerUnionEquiv_cohK0CokerPullback`). For example, it is compatible with
restriction to open formal subschemes.

## Hypotheses

The intersection enters through a closed immersion `k : W ⟶ X` which factors through `i₁` and `i₂`
such that modules formally supported on `V(𝒥₁ ⊔ 𝒥₂)` are formally supported on `W`. This holds if
`ker k = 𝒥₁ ⊔ 𝒥₂`, but also if `W` is a smaller closed formal subscheme with the same formally
supported modules, such as the reduction of a noetherian scheme `V(𝒥₁ ⊔ 𝒥₂)`. Of the formal
schemes, only `W` has to be quasi-compact.

That `X` is the union of `X₁` and `X₂` means `𝒥₁ ⊓ 𝒥₂ = ⊥`. We only assume `𝒥₁ * 𝒥₂ = ⊥`, which is
weaker because `𝒥₁ * 𝒥₂ ≤ 𝒥₁ ⊓ 𝒥₂`. It does not suffice that `𝒥₁ * 𝒥₂` is nilpotent: for
`X = Spec k[t]/(t²)`, `X₁ = V(t)` and `X₂ = ∅`, the map `[E] ↦ [i₁^* E]` is not additive.

## Main definitions

* `TauCeti.FormalScheme.CohK0Coker`: the cokernel of direct image `K′₀(W) → K′₀(Y)` along a closed
  immersion.
* `TauCeti.FormalScheme.cohK0PullbackToCoker`: the restriction `[E] ↦ [i^* E]` to one component,
  with values in the cokernel.
* `TauCeti.FormalScheme.cohK0CokerPushforward` and `TauCeti.FormalScheme.cohK0CokerPullback`: direct
  image along closed immersions and flat inverse image on the cokernels.
* `TauCeti.FormalScheme.cohK0CokerUnionEquiv`: the decomposition of `K′₀(X)` modulo the
  intersection.

## Main results

* `TauCeti.FormalScheme.cohK0Coker_mk_eq_zero_iff`: the classes which vanish in the cokernel are
  the direct images from `K′₀(W)`, for every choice of the universe of `K′₀(W)`.
* `TauCeti.FormalScheme.cohK0CokerUnionEquiv_cohK0CokerPullback`: the decomposition is compatible
  with flat inverse images.
* `TauCeti.FormalScheme.cohK0Pushforward_coprod_surjective`: direct images from the two components
  generate `K′₀(X)`.
* `TauCeti.FormalScheme.cohK0Pushforward_coprod_bijective_of_ker_sup_ker_eq_top`: if the components
  are disjoint, `K′₀(X₁) × K′₀(X₂) → K′₀(X)` is bijective.

## References

* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B, Lemma B.1.
-/

public section

universe w w' w₁ w₂ w₃ w₄ w₅ u

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.FormalScheme

open IdealSheafData (ker)

variable {W X Y Z : FormalScheme.{u}}

section Coker

variable [W.IsLocallyNoetherian] [Y.IsLocallyNoetherian] [EssentiallySmall.{w₁} Y.Coh]
  (p : W ⟶ Y) [IsClosedImmersion p]

/-- The cokernel `K′₀(Y) ⧸ p_* K′₀(W)` of direct image along a closed immersion `p : W ⟶ Y`. The
image does not depend on the universe of `K′₀(W)`, so we fix one in which `K′₀(W)` always exists;
`cohK0Coker_mk_eq_zero_iff` describes the cokernel for every other universe. -/
abbrev CohK0Coker : Type w₁ :=
  CohK0 Y ⧸ (cohK0Pushforward p : CohK0.{u + 1} W →+ CohK0 Y).range

variable [EssentiallySmall.{w} W.Coh]

/-- A class vanishes in the cokernel exactly when it is a direct image from `K′₀(W)`, where `K′₀(W)`
may be taken in any universe. -/
theorem cohK0Coker_mk_eq_zero_iff (y : CohK0 Y) :
    (y : CohK0Coker p) = 0 ↔ y ∈ (cohK0Pushforward p : CohK0.{w} W →+ CohK0 Y).range := by
  rw [QuotientAddGroup.eq_zero_iff, range_cohK0Pushforward, range_cohK0Pushforward]

/-- Direct images from `K′₀(W)` vanish in the cokernel. -/
@[simp]
theorem cohK0Coker_mk_cohK0Pushforward_eq_zero (x : CohK0.{w} W) :
    ((cohK0Pushforward p x : CohK0 Y) : CohK0Coker p) = 0 :=
  (cohK0Coker_mk_eq_zero_iff p _).mpr ⟨x, rfl⟩

end Coker

section Component

variable [W.IsLocallyNoetherian] [X.IsLocallyNoetherian] [Y.IsLocallyNoetherian]
  [EssentiallySmall.{w'} X.Coh] [EssentiallySmall.{w₁} Y.Coh]
  (p : W ⟶ Y) (i : Y ⟶ X) [IsClosedImmersion p] [IsClosedImmersion i]

/-- For closed formal subschemes `W ⊆ Y ⊆ X`, the map
`K′₀(Y) ⧸ K′₀(W) → K′₀(X) ⧸ K′₀(W)` induced by direct image along `i : Y ⟶ X`. -/
noncomputable def cohK0CokerPushforward (k : W ⟶ X) [IsClosedImmersion k] (hk : p ≫ i = k) :
    CohK0Coker p →+ CohK0Coker k :=
  QuotientAddGroup.map _ _ (cohK0Pushforward i) <| by
    subst hk
    rintro _ ⟨x, rfl⟩
    exact ⟨x, (cohK0Pushforward_cohK0Pushforward p i x).symm⟩

@[simp]
theorem cohK0CokerPushforward_mk (k : W ⟶ X) [IsClosedImmersion k] (hk : p ≫ i = k)
    (y : CohK0 Y) :
    cohK0CokerPushforward p i k hk (y : CohK0Coker p) =
      ((cohK0Pushforward i y : CohK0 X) : CohK0Coker k) :=
  (rfl)

/-- Direct image along the identity is the identity on the cokernels. -/
@[simp]
theorem cohK0CokerPushforward_id (h : p ≫ 𝟙 Y = p) :
    cohK0CokerPushforward p (𝟙 Y) p h = AddMonoidHom.id (CohK0Coker p) :=
  QuotientAddGroup.addMonoidHom_ext _ <| AddMonoidHom.ext fun y ↦ by simp

/-- Direct images on the cokernels are compatible with composition of closed immersions. -/
@[simp]
theorem cohK0CokerPushforward_cohK0CokerPushforward [Z.IsLocallyNoetherian]
    [EssentiallySmall.{w₂} Z.Coh] (k : W ⟶ X) [IsClosedImmersion k] (hk : p ≫ i = k)
    (j : X ⟶ Z) [IsClosedImmersion j] (l : W ⟶ Z) [IsClosedImmersion l] (hl : k ≫ j = l)
    (x : CohK0Coker p) :
    (cohK0CokerPushforward k j l hl (cohK0CokerPushforward p i k hk x : CohK0Coker k) :
      CohK0Coker l) = cohK0CokerPushforward p (i ≫ j) l (by rw [← Category.assoc, hk, hl]) x := by
  induction x using QuotientAddGroup.induction_on with | H y => ?_
  simp

variable {𝒦 : X.IdealSheafData} [CompactSpace W]

omit [X.IsLocallyNoetherian] [EssentiallySmall.{w'} X.Coh] in
/-- Let `W ⊆ Y` be closed formal subschemes of `X` such that modules formally supported on
`Y ∩ V(𝒦)` are formally supported on `W`. If the direct image to `X` of a coherent module `G` on `Y`
is formally supported on `V(𝒦)`, then the class of `G` is a direct image from `K′₀(W)`. -/
theorem of_mem_range_cohK0Pushforward_of_formallySupported_pushforward [EssentiallySmall.{w} W.Coh]
    (hW : (ker i ⊔ 𝒦).formallySupported ≤ (ker (p ≫ i)).formallySupported) (G : Y.Coh)
    (hG : 𝒦.formallySupported ((Modules.pushforward i).obj G.obj)) :
    (.of G : CohK0 Y) ∈ (cohK0Pushforward p : CohK0 W →+ CohK0 Y).range := by
  refine of_mem_range_cohK0Pushforward p G ?_
  rw [← IdealSheafData.extension_ker_comp p i]
  refine IdealSheafData.formallySupported_extension_of_pushforward i (hW _ ?_)
  rw [IdealSheafData.formallySupported_sup]
  exact ⟨IdealSheafData.formallySupported_pushforward_of_pow_le_ker (n := 1) (pow_one _).le _, hG⟩

omit [EssentiallySmall.{w'} X.Coh] in
/-- The additivity behind `cohK0PullbackToCoker`. -/
private theorem mk_of_pullback_eq_add (h𝒦 : 𝒦 * ker i = ⊥)
    (hW : (ker i ⊔ 𝒦).formallySupported ≤ (ker (p ≫ i)).formallySupported)
    {S : ShortComplex X.Coh} (hS : S.ShortExact) :
    ((.of ((Coh.pullback i).obj S.X₂) : CohK0 Y) : CohK0Coker p) =
      ((.of ((Coh.pullback i).obj S.X₁) : CohK0 Y) : CohK0Coker p) +
        ((.of ((Coh.pullback i).obj S.X₃) : CohK0 Y) : CohK0Coker p) := by
  have := hS.mono_f
  have := hS.epi_g
  have hex := hS.exact.map_of_epi_of_preservesCokernel (Coh.pullback i) inferInstance inferInstance
  -- the objects of `S.map (Coh.pullback i)` are by definition the inverse images of those of `S`
  have h₁ : .of (kernel ((Coh.pullback i).map S.g)) + .of (kernel ((Coh.pullback i).map S.f)) =
      (.of ((Coh.pullback i).obj S.X₁) : CohK0 Y) := AbelianK0.of_kernel_add_of_kernel_of_exact hex
  have h₂ : (.of ((Coh.pullback i).obj S.X₂) : CohK0 Y) = _ :=
    AbelianK0.of_eq_of_kernel_add ((Coh.pullback i).map S.g)
  have hφ : (.of (kernel ((Coh.pullback i).map S.f)) : CohK0 Y) ∈
      (cohK0Pushforward p : CohK0.{u + 1} W →+ CohK0 Y).range := by
    refine of_mem_range_cohK0Pushforward_of_formallySupported_pushforward p i hW _ ?_
    refine 𝒦.formallySupported.prop_of_iso
      (PreservesKernel.iso (Coh.ι Y ⋙ Modules.pushforward i) _).symm ?_
    have : Mono S.f.hom := by
      rw [← ObjectProperty.ι_map]
      infer_instance
    refine IdealSheafData.formallySupported_of_pow_le_annihilator (n := 1) ?_
    rw [pow_one, Functor.comp_map, ObjectProperty.ι_map, Coh.pullback_map_hom]
    exact Modules.le_annihilator_kernel_pushforward_map_pullback_map i S.f.hom
      (h𝒦.trans_le bot_le)
  have h : (.of ((Coh.pullback i).obj S.X₂) : CohK0 Y) - (.of ((Coh.pullback i).obj S.X₁) +
      .of ((Coh.pullback i).obj S.X₃)) = -.of (kernel ((Coh.pullback i).map S.f)) := by
    rw [h₂, ← h₁]
    abel
  rw [← QuotientAddGroup.mk_add, ← sub_eq_zero, ← QuotientAddGroup.mk_sub, h]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (neg_mem hφ)

/-- **Restriction to a component, modulo the intersection.** Let `i : Y ⟶ X` be a closed immersion
with ideal sheaf `𝒥`, and `𝒦` an ideal sheaf with `𝒦 * 𝒥 = 0`, for instance if `X` is the union of
`Y` and `V(𝒦)`. If modules formally supported on `Y ∩ V(𝒦)` are formally supported on `W ⊆ Y`, then
`[E] ↦ [i^* E]` is a well-defined map `K′₀(X) → K′₀(Y) ⧸ K′₀(W)`. -/
noncomputable def cohK0PullbackToCoker (h𝒦 : 𝒦 * ker i = ⊥)
    (hW : (ker i ⊔ 𝒦).formallySupported ≤ (ker (p ≫ i)).formallySupported) :
    CohK0 X →+ CohK0Coker p :=
  AbelianK0.lift
    { obj E := ((.of ((Coh.pullback i).obj E) : CohK0 Y) : CohK0Coker p)
      map_shortExact _ hS := mk_of_pullback_eq_add p i h𝒦 hW hS }

variable (h𝒦 : 𝒦 * ker i = ⊥)
  (hW : (ker i ⊔ 𝒦).formallySupported ≤ (ker (p ≫ i)).formallySupported)

@[simp]
theorem cohK0PullbackToCoker_of (E : X.Coh) :
    cohK0PullbackToCoker p i h𝒦 hW (.of E : CohK0 X) =
      ((.of ((Coh.pullback i).obj E) : CohK0 Y) : CohK0Coker p) :=
  AbelianK0.lift_of _ _

/-- Restricting a direct image from `Y` back to `Y` is the identity modulo the intersection. -/
@[simp]
theorem cohK0PullbackToCoker_cohK0Pushforward_self (y : CohK0 Y) :
    cohK0PullbackToCoker p i h𝒦 hW (cohK0Pushforward i y : CohK0 X) =
      (y : CohK0Coker p) := by
  suffices (cohK0PullbackToCoker p i h𝒦 hW).comp (cohK0Pushforward i) =
      QuotientAddGroup.mk' _ from DFunLike.congr_fun this y
  refine AbelianK0.hom_ext fun G ↦ ?_
  rw [AddMonoidHom.comp_apply, cohK0Pushforward_of, cohK0PullbackToCoker_of,
    QuotientAddGroup.mk'_apply]
  have h := AbelianK0.of_congr.{w₁} (asIso ((Coh.pullbackPushforwardAdjunction i).counit.app G))
  rw [Functor.comp_obj, Functor.id_obj] at h
  rw [h]

/-- The restriction to `Y` of a class from `W` vanishes modulo `W`. -/
@[simp]
theorem cohK0PullbackToCoker_cohK0Pushforward_comp_eq_zero [EssentiallySmall.{w} W.Coh]
    (x : CohK0 W) :
    cohK0PullbackToCoker p i h𝒦 hW (cohK0Pushforward (p ≫ i) x : CohK0 X) = 0 := by
  rw [← cohK0Pushforward_cohK0Pushforward p i, cohK0PullbackToCoker_cohK0Pushforward_self,
    cohK0Coker_mk_cohK0Pushforward_eq_zero]

/-- The restriction to `Y` of a class from a closed formal subscheme `Z` vanishes modulo the
intersection if modules formally supported on `Z` are formally supported on the other component
`V(𝒦)`, for instance if `Z` is contained in `V(𝒦)`. -/
@[simp]
theorem cohK0PullbackToCoker_cohK0Pushforward_eq_zero_of_formallySupported_le
    [Z.IsLocallyNoetherian] [EssentiallySmall.{w₂} Z.Coh] (j : Z ⟶ X) [IsClosedImmersion j]
    (hj : (ker j).formallySupported ≤ 𝒦.formallySupported) (z : CohK0 Z) :
    cohK0PullbackToCoker p i h𝒦 hW (cohK0Pushforward j z : CohK0 X) = 0 := by
  suffices (cohK0PullbackToCoker p i h𝒦 hW).comp (cohK0Pushforward j : CohK0 Z →+ _) = 0
    from DFunLike.congr_fun this z
  refine AbelianK0.hom_ext fun G ↦ ?_
  rw [AddMonoidHom.comp_apply, cohK0Pushforward_of, cohK0PullbackToCoker_of, zero_apply,
    QuotientAddGroup.eq_zero_iff]
  refine of_mem_range_cohK0Pushforward_of_formallySupported_pushforward p i hW _ ?_
  have hG : 𝒦.formallySupported ((Modules.pushforward j).obj G.obj) :=
    hj _ (IdealSheafData.formallySupported_pushforward_of_pow_le_ker (n := 1) (pow_one _).le G.obj)
  rw [Coh.pullback_obj_obj, Coh.pushforward_obj_obj]
  exact 𝒦.formallySupported.prop_of_epi ((Modules.pullbackPushforwardAdjunction i).unit.app _) hG

end Component

section Union

variable {X₁ X₂ : FormalScheme.{u}} [W.IsLocallyNoetherian] [X.IsLocallyNoetherian]
  [X₁.IsLocallyNoetherian] [X₂.IsLocallyNoetherian] [CompactSpace W]
  [EssentiallySmall.{w'} X.Coh] [EssentiallySmall.{w₁} X₁.Coh] [EssentiallySmall.{w₂} X₂.Coh]
  (i₁ : X₁ ⟶ X) (i₂ : X₂ ⟶ X) [IsClosedImmersion i₁] [IsClosedImmersion i₂]

/-- If `X` is the union of two closed formal subschemes `X₁` and `X₂`, then `K′₀(X)` is generated by
the direct images of `K′₀(X₁)` and `K′₀(X₂)`. -/
theorem cohK0Pushforward_coprod_surjective (hmul : ker i₁ * ker i₂ = ⊥) :
    Function.Surjective ((cohK0Pushforward i₁ : CohK0 X₁ →+ CohK0 X).coprod
      (cohK0Pushforward i₂ : CohK0 X₂ →+ CohK0 X)) := by
  refine AbelianK0.surjective_of_forall_of_mem_range fun E ↦ ?_
  let η := (Coh.pullbackPushforwardAdjunction i₁).unit.app E
  have : Epi η.hom := by
    rw [Coh.pullbackPushforwardAdjunction_unit_app_hom]
    exact Modules.epi_pullbackPushforwardAdjunction_unit_app i₁ E.obj
  rw [← ObjectProperty.ι_map] at this
  have : Epi η := (Coh.ι X).epi_of_epi_map this
  have hη : ker i₂ ≤ SheafOfModules.annihilator (R := X.sheaf) (kernel η).obj := by
    have h := Modules.le_annihilator_kernel_unit_app i₁ (F := E.obj) (𝒦 := ker i₂)
      ((mul_comm _ _).trans_le (hmul.trans_le bot_le))
    rw [← Coh.pullbackPushforwardAdjunction_unit_app_hom, ← ObjectProperty.ι_map] at h
    rw [← ObjectProperty.ι_obj, SheafOfModules.annihilator_eq_of_iso (R := X.sheaf)
      (PreservesKernel.iso (Coh.ι X) η)]
    exact h
  -- the kernel `𝒥₁ E` of `E ⟶ i₁_* i₁^* E` is a direct image from `X₂`
  obtain ⟨G, ⟨e⟩⟩ := (Coh.essImage_pushforward_iff i₂).mpr hη
  refine ⟨(.of ((Coh.pullback i₁).obj E), .of G), ?_⟩
  rw [AddMonoidHom.coprod_apply, cohK0Pushforward_of, cohK0Pushforward_of, AbelianK0.of_congr e,
    add_comm]
  exact (AbelianK0.of_eq_of_kernel_add η).symm

omit [X₂.IsLocallyNoetherian] [EssentiallySmall.{w₂} X₂.Coh] [IsClosedImmersion i₂] in
/-- If `X` is the disjoint union of `X₁` and `X₂`, then direct image along `i₁` has a left inverse
which vanishes on the direct images from closed formal subschemes of `X₂`. -/
private theorem exists_cohK0Pushforward_leftInverse (hmul : ker i₂ * ker i₁ = ⊥)
    (hsup : ker i₁ ⊔ ker i₂ = ⊤) :
    ∃ r : CohK0 X →+ CohK0 X₁, (∀ y : CohK0 X₁, r (cohK0Pushforward i₁ y) = y) ∧
      ∀ {Z : FormalScheme.{u}} [Z.IsLocallyNoetherian] [EssentiallySmall.{w₂} Z.Coh] (j : Z ⟶ X)
        [IsClosedImmersion j] (_ : (ker j).formallySupported ≤ (ker i₂).formallySupported)
        (z : CohK0 Z), r (cohK0Pushforward j z) = 0 := by
  -- the points of `X₁.restrict ⊥` are by definition those of the empty open set
  have : IsEmpty (X₁.restrict ⊥) := inferInstanceAs (IsEmpty (∅ : Set X₁))
  have h : (cohK0Pushforward (X₁.ofRestrict ⊥) : CohK0.{u + 1} _ →+ CohK0 X₁).range = ⊥ :=
    (AddMonoidHom.range_eq_bot_iff).mpr (AddMonoidHom.ext fun x ↦ by
      rw [Subsingleton.elim x 0, map_zero, map_zero])
  let e : CohK0Coker (X₁.ofRestrict ⊥) →+ CohK0 X₁ :=
    QuotientAddGroup.lift _ (AddMonoidHom.id _) (h.trans_le bot_le)
  let r := cohK0PullbackToCoker (X₁.ofRestrict ⊥) i₁ hmul
    (IdealSheafData.formallySupported_anti (le_top.trans_eq hsup.symm))
  refine ⟨e.comp r, fun y ↦ ?_, fun j _ hj z ↦ ?_⟩
  · simp [e, r]
  · simp [r, hj]

/-- If `X` is the disjoint union of two closed formal subschemes `X₁` and `X₂`, then
`K′₀(X₁) × K′₀(X₂) → K′₀(X)` is bijective. -/
theorem cohK0Pushforward_coprod_bijective_of_ker_sup_ker_eq_top (hmul : ker i₁ * ker i₂ = ⊥)
    (hsup : ker i₁ ⊔ ker i₂ = ⊤) :
    Function.Bijective ((cohK0Pushforward i₁ : CohK0 X₁ →+ CohK0 X).coprod
      (cohK0Pushforward i₂ : CohK0 X₂ →+ CohK0 X)) := by
  obtain ⟨r₁, h₁, h₁'⟩ := exists_cohK0Pushforward_leftInverse.{w', w₁, w₂} i₁ i₂
    ((mul_comm _ _).trans hmul) hsup
  obtain ⟨r₂, h₂, h₂'⟩ := exists_cohK0Pushforward_leftInverse.{w', w₂, w₁} i₂ i₁ hmul
    ((sup_comm _ _).trans hsup)
  refine ⟨Function.LeftInverse.injective (g := r₁.prod r₂) fun y ↦ ?_,
    cohK0Pushforward_coprod_surjective i₁ i₂ hmul⟩
  simp [h₁, h₂, h₁' i₂ le_rfl, h₂' i₁ le_rfl]

variable (p₁ : W ⟶ X₁) (p₂ : W ⟶ X₂) (k : W ⟶ X) [IsClosedImmersion p₁] [IsClosedImmersion p₂]
  [IsClosedImmersion k] (hk₁ : p₁ ≫ i₁ = k) (hk₂ : p₂ ≫ i₂ = k) (hmul : ker i₁ * ker i₂ = ⊥)
  (hW : (ker i₁ ⊔ ker i₂).formallySupported ≤ (ker k).formallySupported)

/-- **Decomposition of `K′₀` of a closed union modulo the intersection** (Zhang, Lemma B.1). Let
`X` be the union of two closed formal subschemes `X₁` and `X₂`, and `W` a quasi-compact closed
formal subscheme of both such that modules formally supported on `X₁ ∩ X₂` are formally supported
on `W`, for instance `W = X₁ ∩ X₂`. Then `[E] ↦ ([i₁^* E], [i₂^* E])` is an isomorphism
`K′₀(X) ⧸ K′₀(W) ≃+ K′₀(X₁) ⧸ K′₀(W) × K′₀(X₂) ⧸ K′₀(W)`. -/
noncomputable def cohK0CokerUnionEquiv : CohK0Coker k ≃+ CohK0Coker p₁ × CohK0Coker p₂ :=
  let r₁ := cohK0PullbackToCoker p₁ i₁ ((mul_comm _ _).trans hmul) (hk₁ ▸ hW)
  let r₂ := cohK0PullbackToCoker p₂ i₂ hmul (hk₂ ▸ (congrArg _ (sup_comm _ _)).trans_le hW)
  let f : CohK0Coker k →+ CohK0Coker p₁ × CohK0Coker p₂ :=
    QuotientAddGroup.lift _ (r₁.prod r₂) <| by
      rintro _ ⟨x, rfl⟩
      refine AddMonoidHom.mem_ker.mpr (Prod.ext ?_ ?_)
      · subst hk₁
        exact cohK0PullbackToCoker_cohK0Pushforward_comp_eq_zero ..
      · subst hk₂
        exact cohK0PullbackToCoker_cohK0Pushforward_comp_eq_zero ..
  let g := (cohK0CokerPushforward p₁ i₁ k hk₁).coprod (cohK0CokerPushforward p₂ i₂ k hk₂)
  have hfg (y) : f (g y) = y := by
    obtain ⟨y₁, y₂⟩ := y
    induction y₁ using QuotientAddGroup.induction_on with | H y₁ => ?_
    induction y₂ using QuotientAddGroup.induction_on with | H y₂ => ?_
    simp [f, g, r₁, r₂]
  have hg : Function.Surjective g := by
    intro x
    induction x using QuotientAddGroup.induction_on with | H x => ?_
    obtain ⟨⟨y₁, y₂⟩, rfl⟩ := cohK0Pushforward_coprod_surjective i₁ i₂ hmul x
    exact ⟨(y₁, y₂), by simp [g]⟩
  f.toAddEquiv g (AddMonoidHom.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := hg x
    exact congrArg g (hfg y)) (AddMonoidHom.ext hfg)

/-- The components of the decomposition are the restrictions to `X₁` and `X₂`. By
`cohK0PullbackToCoker_of`, it sends the class of a coherent module `E` to the classes of `i₁^* E`
and `i₂^* E`. -/
@[simp]
theorem cohK0CokerUnionEquiv_mk (x : CohK0 X) :
    cohK0CokerUnionEquiv i₁ i₂ p₁ p₂ k hk₁ hk₂ hmul hW (x : CohK0Coker k) =
      (cohK0PullbackToCoker p₁ i₁ ((mul_comm _ _).trans hmul) (hk₁ ▸ hW) x,
        cohK0PullbackToCoker p₂ i₂ hmul (hk₂ ▸ (congrArg _ (sup_comm _ _)).trans_le hW) x) :=
  (rfl)

/-- The inverse of the decomposition is the sum of the direct images from the components. -/
@[simp]
theorem cohK0CokerUnionEquiv_symm_apply (y : CohK0Coker p₁ × CohK0Coker p₂) :
    (cohK0CokerUnionEquiv i₁ i₂ p₁ p₂ k hk₁ hk₂ hmul hW).symm y =
      (cohK0CokerPushforward p₁ i₁ k hk₁ y.1 + cohK0CokerPushforward p₂ i₂ k hk₂ y.2 :
        CohK0Coker k) :=
  (rfl)

end Union

section FlatPullback

variable {W' Y' : FormalScheme.{u}}
  [W.IsLocallyNoetherian] [Y.IsLocallyNoetherian] [EssentiallySmall.{w₁} Y.Coh]
  [W'.IsLocallyNoetherian] [Y'.IsLocallyNoetherian] [EssentiallySmall.{w₂} Y'.Coh]
  [CompactSpace W']
  (p : W ⟶ Y) (p' : W' ⟶ Y') [IsClosedImmersion p] [IsClosedImmersion p']

/-- The map `K′₀(Y) ⧸ K′₀(W) → K′₀(Y') ⧸ K′₀(W')` induced by inverse image along a flat morphism
`f : Y' ⟶ Y`, if modules formally supported on the inverse image of `W` are formally supported on
the closed formal subscheme `W'` of `Y'`. This holds if `W'` contains the inverse image of `W`, and
on a noetherian scheme `Y'` it suffices that `W'` contains the reduction of the inverse image. -/
noncomputable def cohK0CokerPullback (f : Y' ⟶ Y) [Flat f]
    (h : ((ker p).extension f).formallySupported ≤ (ker p').formallySupported) :
    CohK0Coker p →+ CohK0Coker p' :=
  QuotientAddGroup.map _ _ (cohK0Pullback f) <| by
    suffices ((QuotientAddGroup.mk' _).comp (cohK0Pullback f)).comp (cohK0Pushforward p) =
        (0 : CohK0.{u + 1} W →+ CohK0Coker p') by
      rintro _ ⟨x, rfl⟩
      exact AddSubgroup.mem_comap.mpr
        ((QuotientAddGroup.eq_zero_iff (cohK0Pullback f (cohK0Pushforward p x : CohK0 Y))).mp
          (DFunLike.congr_fun this x))
    refine AbelianK0.hom_ext fun G ↦ ?_
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, cohK0Pushforward_of, cohK0Pullback_of,
      QuotientAddGroup.mk'_apply, zero_apply, QuotientAddGroup.eq_zero_iff]
    refine of_mem_range_cohK0Pushforward p' _ ?_
    rw [Coh.pullback_obj_obj, Coh.pushforward_obj_obj]
    exact h _ <| IdealSheafData.formallySupported_extension_pullback
      (IdealSheafData.formallySupported_pushforward_of_pow_le_ker (n := 1) (pow_one _).le G.obj) f

@[simp]
theorem cohK0CokerPullback_mk (f : Y' ⟶ Y) [Flat f]
    (h : ((ker p).extension f).formallySupported ≤ (ker p').formallySupported) (y : CohK0 Y) :
    cohK0CokerPullback p p' f h (y : CohK0Coker p) =
      ((cohK0Pullback f y : CohK0 Y') : CohK0Coker p') :=
  (rfl)

/-- Inverse image along the identity is the identity on the cokernels. -/
@[simp]
theorem cohK0CokerPullback_id [CompactSpace W]
    (h : ((ker p).extension (𝟙 Y)).formallySupported ≤ (ker p).formallySupported) :
    cohK0CokerPullback p p (𝟙 Y) h = AddMonoidHom.id (CohK0Coker p) :=
  QuotientAddGroup.addMonoidHom_ext _ <| AddMonoidHom.ext fun y ↦ by simp

/-- Inverse images on the cokernels are compatible with composition of flat morphisms. -/
@[simp]
theorem cohK0CokerPullback_cohK0CokerPullback {W'' Y'' : FormalScheme.{u}}
    [W''.IsLocallyNoetherian] [Y''.IsLocallyNoetherian] [EssentiallySmall.{w₃} Y''.Coh]
    [CompactSpace W''] (p'' : W'' ⟶ Y'') [IsClosedImmersion p'']
    (f : Y' ⟶ Y) (f' : Y'' ⟶ Y') [Flat f] [Flat f']
    (h : ((ker p).extension f).formallySupported ≤ (ker p').formallySupported)
    (h' : ((ker p').extension f').formallySupported ≤ (ker p'').formallySupported)
    (x : CohK0Coker p) :
    (cohK0CokerPullback p' p'' f' h' (cohK0CokerPullback p p' f h x : CohK0Coker p') :
      CohK0Coker p'') = cohK0CokerPullback p p'' (f' ≫ f)
        ((congrArg _ (IdealSheafData.extension_comp _ f' f)).trans_le
          ((IdealSheafData.formallySupported_extension_mono h f').trans h')) x := by
  induction x using QuotientAddGroup.induction_on with | H y => ?_
  simp

end FlatPullback

section Naturality

variable {X₁ X₂ W' X' X₁' X₂' : FormalScheme.{u}} [W.IsLocallyNoetherian] [X.IsLocallyNoetherian]
  [X₁.IsLocallyNoetherian] [X₂.IsLocallyNoetherian] [CompactSpace W]
  [EssentiallySmall.{w'} X.Coh] [EssentiallySmall.{w₁} X₁.Coh] [EssentiallySmall.{w₂} X₂.Coh]
  [W'.IsLocallyNoetherian] [X'.IsLocallyNoetherian]
  [X₁'.IsLocallyNoetherian] [X₂'.IsLocallyNoetherian] [CompactSpace W']
  [EssentiallySmall.{w₃} X'.Coh] [EssentiallySmall.{w₄} X₁'.Coh] [EssentiallySmall.{w₅} X₂'.Coh]

/-- **The decomposition is natural for flat morphisms.** Let `X = X₁ ∪ X₂` and `X' = X₁' ∪ X₂'` be
as in `cohK0CokerUnionEquiv`, and `g : X' ⟶ X` a flat morphism which restricts to flat morphisms
`g₁ : X₁' ⟶ X₁` and `g₂ : X₂' ⟶ X₂`. If modules formally supported on the inverse image of
`W` are formally supported on `W'`, for instance if `W'` contains the inverse image of `W`, then the
decompositions are compatible with inverse image along `g`, `g₁` and `g₂`. -/
theorem cohK0CokerUnionEquiv_cohK0CokerPullback
    (i₁ : X₁ ⟶ X) (i₂ : X₂ ⟶ X) (p₁ : W ⟶ X₁) (p₂ : W ⟶ X₂) (k : W ⟶ X)
    [IsClosedImmersion i₁] [IsClosedImmersion i₂] [IsClosedImmersion p₁] [IsClosedImmersion p₂]
    [IsClosedImmersion k] (hk₁ : p₁ ≫ i₁ = k) (hk₂ : p₂ ≫ i₂ = k) (hmul : ker i₁ * ker i₂ = ⊥)
    (hW : (ker i₁ ⊔ ker i₂).formallySupported ≤ (ker k).formallySupported)
    (i₁' : X₁' ⟶ X') (i₂' : X₂' ⟶ X') (p₁' : W' ⟶ X₁') (p₂' : W' ⟶ X₂') (k' : W' ⟶ X')
    [IsClosedImmersion i₁'] [IsClosedImmersion i₂'] [IsClosedImmersion p₁']
    [IsClosedImmersion p₂'] [IsClosedImmersion k'] (hk₁' : p₁' ≫ i₁' = k') (hk₂' : p₂' ≫ i₂' = k')
    (hmul' : ker i₁' * ker i₂' = ⊥)
    (hW' : (ker i₁' ⊔ ker i₂').formallySupported ≤ (ker k').formallySupported)
    (g : X' ⟶ X) (g₁ : X₁' ⟶ X₁) (g₂ : X₂' ⟶ X₂) [Flat g] [Flat g₁] [Flat g₂]
    (h₁ : i₁' ≫ g = g₁ ≫ i₁) (h₂ : i₂' ≫ g = g₂ ≫ i₂)
    (hg : ((ker k).extension g).formallySupported ≤ (ker k').formallySupported)
    (x : CohK0Coker k) :
    cohK0CokerUnionEquiv i₁' i₂' p₁' p₂' k' hk₁' hk₂' hmul' hW'
        (cohK0CokerPullback k k' g hg x : CohK0Coker k') =
      ((cohK0CokerPullback p₁ p₁' g₁
          (IdealSheafData.formallySupported_extension_ker_le_of_comp_eq h₁ hk₁ hk₁' hg)
          (cohK0CokerUnionEquiv i₁ i₂ p₁ p₂ k hk₁ hk₂ hmul hW x).1 : CohK0Coker p₁'),
        (cohK0CokerPullback p₂ p₂' g₂
          (IdealSheafData.formallySupported_extension_ker_le_of_comp_eq h₂ hk₂ hk₂' hg)
          (cohK0CokerUnionEquiv i₁ i₂ p₁ p₂ k hk₁ hk₂ hmul hW x).2 : CohK0Coker p₂')) := by
  have e {Y Y' : FormalScheme.{u}} {i : Y ⟶ X} {i' : Y' ⟶ X'} {f : Y' ⟶ Y} (h : i' ≫ g = f ≫ i)
      (E : X.Coh) : (Coh.pullback i').obj ((Coh.pullback g).obj E) ≅
        (Coh.pullback f).obj ((Coh.pullback i).obj E) :=
    (Coh.pullbackComp i' g).app E ≪≫ eqToIso (by rw [h]) ≪≫ ((Coh.pullbackComp f i).app E).symm
  let u := cohK0CokerUnionEquiv i₁ i₂ p₁ p₂ k hk₁ hk₂ hmul hW
  let u' := cohK0CokerUnionEquiv i₁' i₂' p₁' p₂' k' hk₁' hk₂' hmul' hW'
  let c₁ := cohK0CokerPullback p₁ p₁' g₁
    (IdealSheafData.formallySupported_extension_ker_le_of_comp_eq h₁ hk₁ hk₁' hg)
  let c₂ := cohK0CokerPullback p₂ p₂' g₂
    (IdealSheafData.formallySupported_extension_ker_le_of_comp_eq h₂ hk₂ hk₂' hg)
  suffices (u' : CohK0Coker k' →+ CohK0Coker p₁' × CohK0Coker p₂').comp
      (cohK0CokerPullback k k' g hg) = (c₁.prodMap c₂).comp
        (u : CohK0Coker k →+ CohK0Coker p₁ × CohK0Coker p₂) from
    DFunLike.congr_fun this x
  refine QuotientAddGroup.addMonoidHom_ext _ (AbelianK0.hom_ext fun E ↦ ?_)
  simp [u, u', c₁, c₂, AbelianK0.of_congr (e h₁ E), AbelianK0.of_congr (e h₂ E)]

end Naturality

end TauCeti.FormalScheme
