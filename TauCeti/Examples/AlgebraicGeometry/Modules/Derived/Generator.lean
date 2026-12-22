/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Generator
public import TauCeti.AlgebraicGeometry.Modules.Perfect.DirectImage
import TauCeti.AlgebraicGeometry.Modules.Derived.Locality
import TauCeti.CategoryTheory.ObjectProperty.Orthogonal

/-!
# Tests for the gluing of generators along two opens

The gluing step `Scheme.isZero_of_forall_shift_totalDirectImage_biprod_hom_eq_zero` on a
quasi-separated scheme with `U` quasi-compact, and its two degenerate cases.

* For `U = ⊥` and `V = ⊤`, every object vanishes on `V ⊓ U` and on `U`. So the hypothesis on `K`
  says that `K` generates, and the conclusion holds for every `Q`.
* For `V ≤ U`, an object of `D(𝒪_V)` that vanishes on `V ⊓ U` is zero, and the conclusion says that
  `Q` generates.
-/

open CategoryTheory Limits DerivedCategory AlgebraicGeometry AlgebraicGeometry.Scheme
open Scheme.Modules

namespace TauCeti.AlgebraicGeometry.Coherent

universe w₁ w₂ w₃ u

variable {X : Scheme.{u}} [HasDerivedCategory.{w₁} X.Modules]

section Gluing

variable {U V : X.Opens} [HasDerivedCategory.{w₂} U.toScheme.Modules]
  [HasDerivedCategory.{w₂} V.toScheme.Modules] [HasDerivedCategory.{w₃} (V ⊓ U).toScheme.Modules]

/-- On a quasi-separated scheme covered by a quasi-compact open `U` and an open `V`, the object
`K' ⊞ Q` of the gluing step is perfect and generates `D_QCoh(𝒪_X)`. -/
example [QuasiSeparatedSpace X] [CompactSpace U] (hUV : U ⊔ V = ⊤)
    {K : DerivedCategory V.toScheme.Modules} (hKperf : isPerfect V K)
    (hK : IsZero ((X.homOfLE (inf_le_left : V ⊓ U ≤ V)).derivedRestrict.obj K))
    (hKgen : ∀ N, DQCoh V N →
      IsZero ((X.homOfLE (inf_le_left : V ⊓ U ≤ V)).derivedRestrict.obj N) →
      (∀ (n : ℤ) (a : K⟦n⟧ ⟶ N), a = 0) → IsZero N)
    {Q : DerivedCategory X.Modules} (hQ : isPerfect X Q)
    {P₀ : DerivedCategory U.toScheme.Modules} (r : Retract P₀ (U.ι.derivedRestrict.obj Q))
    (hP₀ : ∀ N, DQCoh U N → (∀ (n : ℤ) (a : P₀⟦n⟧ ⟶ N), a = 0) → IsZero N) :
    isPerfect X (V.ι.totalDirectImage.obj K ⊞ Q) ∧ ∀ E, DQCoh X E →
      (∀ (n : ℤ) (a : (V.ι.totalDirectImage.obj K ⊞ Q)⟦n⟧ ⟶ E), a = 0) → IsZero E :=
  ⟨(isPerfect X).prop_biprod_of_isClosedUnderBinaryProducts
    ((isPerfect_totalDirectImage_obj_iff hUV hK).2 hKperf) hQ,
    fun _ ↦ isZero_of_forall_shift_totalDirectImage_biprod_hom_eq_zero hUV hK hKgen r hP₀⟩

omit [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} U.toScheme.Modules] in
/-- For `V ≤ U`, an object of `D(𝒪_V)` that vanishes on `V ⊓ U` is zero, because `V ⊓ U ⟶ V` is an
isomorphism. -/
public theorem isZero_of_isZero_derivedRestrict_inf_of_le (hVU : V ≤ U)
    {N : DerivedCategory V.toScheme.Modules}
    (hN : IsZero ((X.homOfLE (inf_le_left : V ⊓ U ≤ V)).derivedRestrict.obj N)) : IsZero N :=
  have : IsIso (X.homOfLE (inf_le_left : V ⊓ U ≤ V)) :=
    ⟨X.homOfLE (le_inf le_rfl hVU), by simp, by simp⟩
  IsZero.of_full_of_faithful_of_isZero _ _ hN

/-- For `V ≤ U`, the gluing step says that `Q` generates `D_QCoh(𝒪_X)` if a direct summand of its
restriction to `U` generates `D_QCoh(𝒪_U)`: the object `K` is zero. -/
example [QuasiCompact U.ι] (hUV : U ⊔ V = ⊤) (hVU : V ≤ U)
    {K : DerivedCategory V.toScheme.Modules}
    (hK : IsZero ((X.homOfLE (inf_le_left : V ⊓ U ≤ V)).derivedRestrict.obj K))
    {Q : DerivedCategory X.Modules} {P₀ : DerivedCategory U.toScheme.Modules}
    (r : Retract P₀ (U.ι.derivedRestrict.obj Q))
    (hP₀ : ∀ N, DQCoh U N → (∀ (n : ℤ) (a : P₀⟦n⟧ ⟶ N), a = 0) → IsZero N) :
    IsZero K ∧ ∀ E, DQCoh X E → (∀ (n : ℤ) (a : Q⟦n⟧ ⟶ E), a = 0) → IsZero E := by
  have hK₀ := isZero_of_isZero_derivedRestrict_inf_of_le hVU hK
  refine ⟨hK₀, fun E hE h ↦ isZero_of_forall_shift_totalDirectImage_biprod_hom_eq_zero hUV hK
    (fun _ _ hN _ ↦ isZero_of_isZero_derivedRestrict_inf_of_le hVU hN) r hP₀ hE fun n ↦ ?_⟩
  -- The projection from `K' ⊞ Q` to `Q` is an isomorphism.
  have hfst : (biprod.fst : V.ι.totalDirectImage.obj K ⊞ Q ⟶ _) = 0 :=
    (V.ι.totalDirectImage.map_isZero hK₀).eq_of_tgt _ _
  refine ((⟨biprod.snd, biprod.inr, ?_⟩ : Retract (V.ι.totalDirectImage.obj K ⊞ Q) Q).map
    (shiftFunctor _ n)).hom_eq_zero (h n)
  simpa [hfst] using biprod.total (X := V.ι.totalDirectImage.obj K) (Y := Q)

end Gluing

section Bot

variable [HasDerivedCategory.{w₂} (⊥ : X.Opens).toScheme.Modules]
  [HasDerivedCategory.{w₂} (⊤ : X.Opens).toScheme.Modules]
  [HasDerivedCategory.{w₃} (⊤ ⊓ ⊥ : X.Opens).toScheme.Modules]

/-- For `U = ⊥` and `V = ⊤`, the gluing step says that the sum of a generator of `D_QCoh(𝒪_X)` with
every object `Q` is a generator. -/
example {K : DerivedCategory (⊤ : X.Opens).toScheme.Modules}
    (hK : ∀ N, DQCoh (⊤ : X.Opens) N → (∀ (n : ℤ) (a : K⟦n⟧ ⟶ N), a = 0) → IsZero N)
    (Q : DerivedCategory X.Modules) {E : DerivedCategory X.Modules} (hE : DQCoh X E)
    (h : ∀ (n : ℤ) (a : ((⊤ : X.Opens).ι.totalDirectImage.obj K ⊞ Q)⟦n⟧ ⟶ E), a = 0) :
    IsZero E := by
  have : IsEmpty (⊥ : X.Opens).toScheme := ⟨fun x ↦ TopologicalSpace.Opens.mem_bot.1 x.property⟩
  have : IsEmpty (⊤ ⊓ ⊥ : X.Opens).toScheme :=
    ⟨fun x ↦ TopologicalSpace.Opens.mem_bot.1 x.property.2⟩
  have : QuasiCompact (⊥ : X.Opens).ι := ⟨fun _ _ _ ↦ (Set.toFinite _).isCompact⟩
  exact isZero_of_forall_shift_totalDirectImage_biprod_hom_eq_zero (U := ⊥) (V := ⊤) (by simp)
    (isZero_derivedCategory_of_isEmpty _) (fun N hN _ ↦ hK N hN) (.refl _)
    (fun _ _ _ ↦ isZero_derivedCategory_of_isEmpty _) hE h

end Bot

end TauCeti.AlgebraicGeometry.Coherent
