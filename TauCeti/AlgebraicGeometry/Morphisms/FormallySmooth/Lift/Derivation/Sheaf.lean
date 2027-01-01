/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth.Lift.Torsor
public import TauCeti.AlgebraicGeometry.Scheme.Opens
import Mathlib.Algebra.Category.Grp.Limits
import TauCeti.Order.CompleteBooleanAlgebra
import TauCeti.Topology.Sheaves.Presheaf

/-!
# The sheaf of derivations into the ideal of a first-order thickening

Let `f : X ⟶ S` be a morphism of schemes, `i : T ⟶ T'` a morphism and `a : T ⟶ X`. Over an open
`U` of `T'`, a *local derivation* is a compatible family of maps `Γ(X, V) → Γ(T', U')`, for opens
`V` of `X` and opens `U' ≤ U` of `T'` with `i⁻¹(U') ≤ a⁻¹(V)`, satisfying the axioms of
`TauCeti.AlgebraicGeometry.IsLiftDerivation` (`TauCeti.AlgebraicGeometry.LocalLiftDerivation`).
Restricting the opens `U'` makes the local derivations a presheaf of abelian groups on `T'`
(`TauCeti.AlgebraicGeometry.liftDerivationPresheaf i a f`), and since the structure sheaves of
`T'` and `T` are sheaves, it is a sheaf (`TauCeti.AlgebraicGeometry.isSheaf_liftDerivationPresheaf`,
`TauCeti.AlgebraicGeometry.liftDerivationSheaf`). When `i` is a first-order thickening with ideal
sheaf `I`, this is mathematically the sheaf `U ↦ Der_{f⁻¹𝒪_S}(a⁻¹𝒪_X, I)(U)`, which corresponds to
`Hom_{𝒪_T}(a^* Ω_{X/S}, I)`; that identification is not formalized here.

Over `U`, the local derivations are the derivations `TauCeti.AlgebraicGeometry.LiftDerivation` of
the restricted data `i ∣_ U` and `(i ⁻¹ᵁ U).ι ≫ a`, which act on the lifts over `U`
(`TauCeti.AlgebraicGeometry.LocalLiftDerivation.toLiftDerivation`, an additive equivalence). The
two descriptions differ only in how the opens of `U` are indexed: by opens of `T'` contained in
`U`, or by opens of the scheme `U`.

## Main definitions

* `TauCeti.AlgebraicGeometry.LocalLiftDerivation i a f U`: the local derivations over `U`.
* `TauCeti.AlgebraicGeometry.LocalLiftDerivation.restrict`: restriction to a smaller open.
* `TauCeti.AlgebraicGeometry.liftDerivationSheaf i a f`: the sheaf of local derivations on `T'`.
* `TauCeti.AlgebraicGeometry.LocalLiftDerivation.toLiftDerivation`: the local derivations over
  `U` are the derivations of the data restricted to `U`.

## Main results

* `TauCeti.AlgebraicGeometry.isSheaf_liftDerivationPresheaf`: local derivations glue.

## References

* [Stacks Project, Lemma 37.9.5](https://stacks.math.columbia.edu/tag/04FJ): the sheaf of lifts
  is a torsor under this sheaf.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry

variable {T T' X S : Scheme.{u}} (i : T ⟶ T') (a : T ⟶ X) (f : X ⟶ S)

/-- The families of maps on sections underlying a local derivation over an open `U` of `T'`: to
an open `V` of `X` and an open `U' ≤ U` of `T'` whose part in `T` maps into `V` they assign a map
`Γ(X, V) → Γ(T', U')`. -/
abbrev LocalLiftDerivationData (U : T'.Opens) : Type u :=
  ∀ (V : X.Opens) (U' : {U' : T'.Opens // U' ≤ U ∧ i ⁻¹ᵁ U' ≤ a ⁻¹ᵁ V}),
    Γ(X, V) → Γ(T', U'.val)

/-- A family of maps `D V U' : Γ(X, V) → Γ(T', U')`, for `U' ≤ U`, is a derivation of `𝒪_X` over
`𝒪_S` into the ideal sheaf of `i` over `U`, along `a`: the axioms of `IsLiftDerivation`, for the
opens of `T'` contained in `U`. -/
structure IsLocalLiftDerivation {U : T'.Opens} (D : LocalLiftDerivationData i a U) : Prop where
  /-- Each `D V U'` is additive. -/
  map_add (V U' h) (x y : Γ(X, V)) : D V ⟨U', h⟩ (x + y) = D V ⟨U', h⟩ x + D V ⟨U', h⟩ y
  /-- `D` takes values in the ideal sheaf of `i`. -/
  app_apply_eq_zero (V U' h) (x : Γ(X, V)) : i.app U' (D V ⟨U', h⟩ x) = 0
  /-- `D` is compatible with restriction. -/
  apply_map {V V' : X.Opens} {U₁ U₂ : T'.Opens} (h h') (hV : V' ≤ V) (hU : U₂ ≤ U₁)
    (x : Γ(X, V)) : D V' ⟨U₂, h'⟩ (X.presheaf.map (homOfLE hV).op x) =
      T'.presheaf.map (homOfLE hU).op (D V ⟨U₁, h⟩ x)
  /-- The Leibniz rule, with `𝒪_X` acting on the ideal sheaf of `i` through `a`. -/
  leibniz (V U') (h : U' ≤ U ∧ i ⁻¹ᵁ U' ≤ a ⁻¹ᵁ V) (x y : Γ(X, V)) (x' y' : Γ(T', U'))
    (hx : i.app U' x' = a.appLE V _ h.2 x) (hy : i.app U' y' = a.appLE V _ h.2 y) :
    D V ⟨U', h⟩ (x * y) = x' * D V ⟨U', h⟩ y + y' * D V ⟨U', h⟩ x
  /-- `D` kills the sections pulled back from `S`. -/
  map_appLE (W : S.Opens) (V U' h) (e : V ≤ f ⁻¹ᵁ W) (s : Γ(S, W)) :
    D V ⟨U', h⟩ (f.appLE W V e s) = 0

/-- The additive group of local derivations over an open `U` of `T'`. -/
def localLiftDerivations (U : T'.Opens) : AddSubgroup (LocalLiftDerivationData i a U) where
  carrier := {D | IsLocalLiftDerivation i a f D}
  zero_mem' := ⟨by simp, by simp, by simp, by simp, by simp⟩
  add_mem' {D D'} hD hD' :=
    ⟨fun V U h x y ↦ by simp [hD.map_add, hD'.map_add]; abel,
      fun V U h x ↦ by simp [hD.app_apply_eq_zero, hD'.app_apply_eq_zero],
      fun h h' hV hU x ↦ by simp [hD.apply_map h h' hV hU, hD'.apply_map h h' hV hU],
      fun V U h x y x' y' hx hy ↦ by
        simp [hD.leibniz V U h x y x' y' hx hy, hD'.leibniz V U h x y x' y' hx hy]; ring,
      fun W V U h e s ↦ by simp [hD.map_appLE, hD'.map_appLE]⟩
  neg_mem' {D} hD :=
    ⟨fun V U h x y ↦ by simp [hD.map_add]; abel,
      fun V U h x ↦ by simp [hD.app_apply_eq_zero],
      fun h h' hV hU x ↦ by simp [hD.apply_map h h' hV hU],
      fun V U h x y x' y' hx hy ↦ by simp [hD.leibniz V U h x y x' y' hx hy]; ring,
      fun W V U h e s ↦ by simp [hD.map_appLE]⟩

/-- Membership in `localLiftDerivations` is `IsLocalLiftDerivation`. -/
theorem mem_localLiftDerivations {U : T'.Opens} {D : LocalLiftDerivationData i a U} :
    D ∈ localLiftDerivations i a f U ↔ IsLocalLiftDerivation i a f D :=
  Iff.rfl

/-- The local derivations over an open `U` of `T'`: derivations of `𝒪_X` over `𝒪_S` into the
ideal sheaf of `i : T ⟶ T'` over `U`, along `a : T ⟶ X`. -/
abbrev LocalLiftDerivation (U : T'.Opens) : Type u := localLiftDerivations i a f U

variable {i a f}

namespace LocalLiftDerivation

variable {U : T'.Opens}

/-- The defining properties of a local derivation. -/
theorem isLocalLiftDerivation (D : LocalLiftDerivation i a f U) :
    IsLocalLiftDerivation i a f D.val :=
  D.property

/-- Two local derivations with the same values are equal. -/
@[ext]
theorem ext {D D' : LocalLiftDerivation i a f U}
    (h : ∀ V U' x, D.val V U' x = D'.val V U' x) : D = D' :=
  Subtype.ext (funext fun V ↦ funext fun U' ↦ funext fun x ↦ h V U' x)

/-- Compatibility with restriction, for a fixed open of `X`. -/
theorem apply_map_self (D : LocalLiftDerivation i a f U) {V : X.Opens} {U₁ U₂ : T'.Opens}
    (h h') (hU : U₂ ≤ U₁) (x : Γ(X, V)) :
    D.val V ⟨U₂, h'⟩ x = T'.presheaf.map (homOfLE hU).op (D.val V ⟨U₁, h⟩ x) := by
  simpa using D.isLocalLiftDerivation.apply_map h h' le_rfl hU x

/-- Restricting a local derivation over `U₁` to an open `U₂ ≤ U₁`. -/
def restrict {U₁ U₂ : T'.Opens} (hU : U₂ ≤ U₁) :
    LocalLiftDerivation i a f U₁ →+ LocalLiftDerivation i a f U₂ where
  toFun D := ⟨fun V U' x ↦ D.val V ⟨U'.val, U'.property.1.trans hU, U'.property.2⟩ x,
    let hD := D.isLocalLiftDerivation
    (mem_localLiftDerivations i a f).2 ⟨fun V U' _ x y ↦ hD.map_add V U' _ x y,
      fun V U' _ x ↦ hD.app_apply_eq_zero V U' _ x,
      fun _ _ hV hU' x ↦ hD.apply_map _ _ hV hU' x,
      fun V U' _ x y x' y' hx hy ↦ hD.leibniz V U' _ x y x' y' hx hy,
      fun W V U' _ e s ↦ hD.map_appLE W V U' _ e s⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The values of a restricted local derivation. -/
@[simp]
theorem restrict_val {U₁ U₂ : T'.Opens} (hU : U₂ ≤ U₁) (D : LocalLiftDerivation i a f U₁)
    (V : X.Opens) (U') (x : Γ(X, V)) :
    (restrict hU D).val V U' x = D.val V ⟨U'.val, U'.property.1.trans hU, U'.property.2⟩ x :=
  (rfl)

/-- Restricting a local derivation to the same open does nothing. -/
@[simp]
theorem restrict_rfl (D : LocalLiftDerivation i a f U) : restrict le_rfl D = D := by
  ext
  simp

/-- Restricting a local derivation twice is restricting it once. -/
@[simp]
theorem restrict_restrict {U₁ U₂ U₃ : T'.Opens} (h₁ : U₂ ≤ U₁) (h₂ : U₃ ≤ U₂)
    (D : LocalLiftDerivation i a f U₁) :
    restrict h₂ (restrict h₁ D) = restrict (h₂.trans h₁) D := by
  ext
  simp

end LocalLiftDerivation

variable (i a f) in
/-- The **presheaf of derivations** on `T'`: over an open `U`, the local derivations over `U`,
with restriction to smaller opens. -/
noncomputable abbrev liftDerivationPresheaf : TopCat.Presheaf AddCommGrpCat.{u} T'.carrier where
  obj U := AddCommGrpCat.of (LocalLiftDerivation i a f U.unop)
  map g := AddCommGrpCat.ofHom (LocalLiftDerivation.restrict g.unop.le)
  map_id _ := by
    ext
    simp
  map_comp _ _ := by
    ext
    simp

section Gluing

/-! ### Gluing local derivations -/

variable {ι : Type u} {U : ι → T'.Opens} (sf : ∀ k, LocalLiftDerivation i a f (U k))
  (hsf : ∀ k l, LocalLiftDerivation.restrict inf_le_left (sf k) =
    LocalLiftDerivation.restrict inf_le_right (sf l))

include hsf in
/-- Compatible local derivations agree on opens contained in two members of the cover. -/
private theorem val_eq_val_of_compatible {k l : ι} {V : X.Opens} {U' : T'.Opens}
    (hk : U' ≤ U k) (hl : U' ≤ U l) (h : i ⁻¹ᵁ U' ≤ a ⁻¹ᵁ V) (x : Γ(X, V)) :
    (sf k).val V ⟨U', hk, h⟩ x = (sf l).val V ⟨U', hl, h⟩ x :=
  congrArg (fun D : LocalLiftDerivation i a f (U k ⊓ U l) ↦ D.val V ⟨U', le_inf hk hl, h⟩ x)
    (hsf k l)

include hsf in
/-- The values of compatible local derivations on the intersections of an open `U' ≤ ⨆ U k` with
the `U k` glue. -/
private theorem exists_glue {V : X.Opens} {U' : T'.Opens} (hU' : U' ≤ ⨆ k, U k)
    (h : i ⁻¹ᵁ U' ≤ a ⁻¹ᵁ V) (x : Γ(X, V)) :
    ∃! s : Γ(T', U'), ∀ k, T'.presheaf.map (homOfLE (inf_le_left : U' ⊓ U k ≤ U')).op s =
      (sf k).val V ⟨U' ⊓ U k, inf_le_right, (i.preimage_mono inf_le_left).trans h⟩ x := by
  refine T'.sheaf.existsUnique_gluing' (fun k ↦ U' ⊓ U k) U' (fun _ ↦ homOfLE inf_le_left)
    (le_iSup_inf_of_le_iSup hU') _ fun k l ↦ ?_
  have h₁₂ : i ⁻¹ᵁ ((U' ⊓ U k) ⊓ (U' ⊓ U l)) ≤ a ⁻¹ᵁ V :=
    (i.preimage_mono (inf_le_left.trans inf_le_left)).trans h
  have e₁ := (sf k).apply_map_self ⟨inf_le_right, (i.preimage_mono inf_le_left).trans h⟩
    ⟨inf_le_left.trans inf_le_right, h₁₂⟩ inf_le_left x
  have e₂ := (sf l).apply_map_self ⟨inf_le_right, (i.preimage_mono inf_le_left).trans h⟩
    ⟨inf_le_right.trans inf_le_right, h₁₂⟩ inf_le_right x
  exact e₁.symm.trans ((val_eq_val_of_compatible (k := k) (l := l) sf hsf
    (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right) h₁₂ x).trans e₂)

/-- The glued values of compatible local derivations. -/
private noncomputable def glueData : LocalLiftDerivationData i a (⨆ k, U k) :=
  fun _ U' x ↦ (exists_glue sf hsf U'.property.1 U'.property.2 x).exists.choose

/-- The glued values restrict to the given ones. -/
private theorem map_glueData (V : X.Opens) (U') (k : ι) (x : Γ(X, V)) :
    T'.presheaf.map (homOfLE (inf_le_left : U'.val ⊓ U k ≤ U'.val)).op
        (glueData sf hsf V U' x) =
      (sf k).val V
        ⟨U'.val ⊓ U k, inf_le_right, (i.preimage_mono inf_le_left).trans U'.property.2⟩ x :=
  (exists_glue sf hsf U'.property.1 U'.property.2 x).exists.choose_spec k

/-- The glued values form a local derivation. -/
private theorem isLocalLiftDerivation_glueData :
    IsLocalLiftDerivation i a f (glueData sf hsf) := by
  have hcov {U' : T'.Opens} (hU' : U' ≤ ⨆ k, U k) : i ⁻¹ᵁ U' ≤ ⨆ k, i ⁻¹ᵁ (U' ⊓ U k) := by
    intro t ht
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 (le_iSup_inf_of_le_iSup hU' ht)
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨k, hk⟩
  constructor
  · intro V U' h x y
    refine T'.IsSheaf.eq_of_locally_eq_inf h.1 _ _ fun k ↦ ?_
    rw [map_add, map_glueData sf hsf V ⟨U', h⟩, map_glueData sf hsf V ⟨U', h⟩,
      map_glueData sf hsf V ⟨U', h⟩, (sf k).isLocalLiftDerivation.map_add]
  · intro V U' h x
    refine T.sheaf.eq_of_locally_eq' (fun k ↦ i ⁻¹ᵁ (U' ⊓ U k)) (i ⁻¹ᵁ U')
      (fun _ ↦ homOfLE (i.preimage_mono inf_le_left)) (hcov h.1) _ _ fun k ↦ ?_
    -- `TopCat.Sheaf.eq_of_locally_eq'` restricts along `T.sheaf`; these are the restriction
    -- maps of `T.presheaf`, the form `Scheme.Hom.app_presheaf_map_apply` produces.
    change T.presheaf.map _ _ = T.presheaf.map _ _
    rw [map_zero, ← i.app_presheaf_map_apply inf_le_left, map_glueData sf hsf V ⟨U', h⟩,
      (sf k).isLocalLiftDerivation.app_apply_eq_zero]
  · intro V V' U₁ U₂ h h' hV hU x
    refine T'.IsSheaf.eq_of_locally_eq_inf h'.1 _ _ fun k ↦ ?_
    rw [map_glueData sf hsf V' ⟨U₂, h'⟩, ← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp,
      (sf k).isLocalLiftDerivation.apply_map
        ⟨inf_le_right, (i.preimage_mono inf_le_left).trans h.2⟩ _ hV (inf_le_inf_right _ hU),
      ← map_glueData sf hsf V ⟨U₁, h⟩, ← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp]
    -- Both composites are the unique morphism `U₂ ⊓ U k ⟶ U₁` of the thin category of opens.
    rfl
  · intro V U' h x y x' y' hx hy
    refine T'.IsSheaf.eq_of_locally_eq_inf h.1 _ _ fun k ↦ ?_
    have h₂ : i ⁻¹ᵁ (U' ⊓ U k) ≤ a ⁻¹ᵁ V := (i.preimage_mono inf_le_left).trans h.2
    rw [map_add, map_mul, map_mul, map_glueData sf hsf V ⟨U', h⟩, map_glueData sf hsf V ⟨U', h⟩,
      map_glueData sf hsf V ⟨U', h⟩,
      (sf k).isLocalLiftDerivation.leibniz V _ ⟨inf_le_right, h₂⟩ x y _ _
        (i.app_presheaf_map_eq_appLE inf_le_left h.2 h₂ hx)
        (i.app_presheaf_map_eq_appLE inf_le_left h.2 h₂ hy)]
  · intro W V U' h e s
    refine T'.IsSheaf.eq_of_locally_eq_inf h.1 _ _ fun k ↦ ?_
    rw [map_glueData sf hsf V ⟨U', h⟩, map_zero, (sf k).isLocalLiftDerivation.map_appLE]

/-- The local derivation glued from compatible local derivations. -/
private noncomputable def glue : LocalLiftDerivation i a f (⨆ k, U k) :=
  ⟨glueData sf hsf, isLocalLiftDerivation_glueData sf hsf⟩

/-- The glued local derivation restricts to the given ones. -/
private theorem restrict_glue (k : ι) :
    LocalLiftDerivation.restrict (le_iSup U k) (glue sf hsf) = sf k := by
  ext V U' x
  obtain ⟨U', hk, h⟩ := U'
  have hU' : U' ≤ ⨆ k, U k := hk.trans (le_iSup U k)
  refine T'.IsSheaf.eq_of_locally_eq_inf hU' _ _ fun l ↦ ?_
  have hl : i ⁻¹ᵁ (U' ⊓ U l) ≤ a ⁻¹ᵁ V := (i.preimage_mono inf_le_left).trans h
  rw [LocalLiftDerivation.restrict_val]
  refine (map_glueData sf hsf V ⟨U', hU', h⟩ l x).trans ?_
  rw [← LocalLiftDerivation.apply_map_self (sf k) ⟨hk, h⟩ ⟨inf_le_left.trans hk, hl⟩]
  exact val_eq_val_of_compatible (k := l) (l := k) sf hsf inf_le_right (inf_le_left.trans hk) hl x

end Gluing

variable (i a f) in
/-- **The presheaf of derivations is a sheaf**: local derivations over the members of an open
cover that agree on the overlaps glue uniquely, since the structure sheaves of `T'` and `T` are
sheaves. -/
theorem isSheaf_liftDerivationPresheaf : (liftDerivationPresheaf i a f).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  refine ⟨glue (U := U) sf hsf, fun k ↦ restrict_glue sf hsf k, fun s hs ↦ ?_⟩
  refine LocalLiftDerivation.ext fun V U' x ↦ ?_
  obtain ⟨U', hU', h⟩ := U'
  refine T'.IsSheaf.eq_of_locally_eq_inf hU' _ _ fun k ↦ ?_
  refine Eq.trans ?_ (map_glueData sf hsf V ⟨U', hU', h⟩ k x).symm
  rw [← LocalLiftDerivation.apply_map_self _ ⟨hU', h⟩]
  exact congrArg (fun D : LocalLiftDerivation i a f (U k) ↦
    D.val V ⟨U' ⊓ U k, inf_le_right, (i.preimage_mono inf_le_left).trans h⟩ x) (hs k)

variable (i a f) in
/-- The **sheaf of derivations** on `T'`: the presheaf of local derivations
`liftDerivationPresheaf i a f`, which is a sheaf by `isSheaf_liftDerivationPresheaf`. -/
noncomputable abbrev liftDerivationSheaf : TopCat.Sheaf AddCommGrpCat.{u} T'.carrier :=
  ⟨liftDerivationPresheaf i a f, isSheaf_liftDerivationPresheaf i a f⟩

namespace LiftDerivation

/-- A global lift derivation is a local lift derivation over the top open. -/
def equivLocalTop : LiftDerivation i a f ≃+ LocalLiftDerivation i a f ⊤ where
  toFun D := ⟨fun V U x ↦ D.val V ⟨U.val, U.property.2⟩ x,
    let hD := D.isLiftDerivation
    (mem_localLiftDerivations i a f).2
      ⟨fun V U _ x y ↦ hD.map_add V U _ x y,
        fun V U _ x ↦ hD.app_apply_eq_zero V U _ x,
        fun _ _ hV hU x ↦ hD.apply_map _ _ hV hU x,
        fun V U _ x y x' y' hx hy ↦ hD.leibniz V U _ x y x' y' hx hy,
        fun W V U _ e s ↦ hD.map_appLE W V U _ e s⟩⟩
  invFun D := ⟨fun V U x ↦ D.val V ⟨U.val, le_top, U.property⟩ x,
    let hD := D.isLocalLiftDerivation
    (mem_liftDerivations i a f).2
      ⟨fun V U _ x y ↦ hD.map_add V U _ x y,
        fun V U _ x ↦ hD.app_apply_eq_zero V U _ x,
        fun _ _ hV hU x ↦ hD.apply_map _ _ hV hU x,
        fun V U _ x y x' y' hx hy ↦ hD.leibniz V U _ x y x' y' hx hy,
        fun W V U _ e s ↦ hD.map_appLE W V U _ e s⟩⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ funext fun ⟨_, _⟩ ↦ rfl)
  right_inv _ := LocalLiftDerivation.ext fun _ ⟨_, _⟩ _ ↦ rfl
  map_add' _ _ := LocalLiftDerivation.ext fun _ _ _ ↦ rfl

/-- Evaluate the associated top-open derivation on a local section. -/
@[simp]
theorem equivLocalTop_apply_val (D : LiftDerivation i a f) (V : X.Opens) (U) (x : Γ(X, V)) :
    (equivLocalTop D).val V U x = D.val V ⟨U.val, U.property.2⟩ x :=
  (rfl)

/-- Evaluate the global derivation associated to one over the top open. -/
@[simp]
theorem equivLocalTop_symm_apply_val (D : LocalLiftDerivation i a f ⊤) (V : X.Opens) (U)
    (x : Γ(X, V)) :
    (equivLocalTop.symm D).val V U x = D.val V ⟨U.val, le_top, U.property⟩ x :=
  (rfl)

end LiftDerivation

namespace LocalLiftDerivation

/-! ### Local derivations as derivations of the restricted data -/

variable {U : T'.Opens}

/-- The values of a local derivation over `U`, indexed by the opens of the scheme `U`. -/
private noncomputable def toLiftDerivationData (D : LocalLiftDerivation i a f U) :
    LiftDerivationData (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) :=
  fun V U'' x ↦ (U.ι.appIso U''.val).hom
    (D.val V ⟨U.ι ''ᵁ U''.val, U.ι_image_le U''.val,
      i.preimage_ι_image_le_of_morphismRestrict U''.property⟩ x)

/-- The values of `toLiftDerivationData D`. -/
private theorem toLiftDerivationData_apply (D : LocalLiftDerivation i a f U) (V : X.Opens) (U'')
    (x : Γ(X, V)) :
    toLiftDerivationData D V U'' x = (U.ι.appIso U''.val).hom
      (D.val V ⟨U.ι ''ᵁ U''.val, U.ι_image_le U''.val,
        i.preimage_ι_image_le_of_morphismRestrict U''.property⟩ x) :=
  (rfl)

/-- The values of a local derivation over `U`, indexed by the opens of the scheme `U`, form a
derivation for the data restricted to `U`. -/
private theorem isLiftDerivation_toLiftDerivationData (D : LocalLiftDerivation i a f U) :
    IsLiftDerivation (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f (toLiftDerivationData D) where
  map_add V U'' h x y := by
    simp only [toLiftDerivationData_apply, D.isLocalLiftDerivation.map_add, map_add]
  app_apply_eq_zero V U'' h x := by
    rw [toLiftDerivationData_apply,
      ← map_zero (ConcreteCategory.hom (((i ⁻¹ᵁ U).ι ≫ a).appLE V _ h)),
      i.morphismRestrict_app_appIso_hom_eq_appLE_iff h, D.isLocalLiftDerivation.app_apply_eq_zero,
      map_zero]
  apply_map h h' hV hU x := by
    rw [toLiftDerivationData_apply, toLiftDerivationData_apply,
      D.isLocalLiftDerivation.apply_map _ _ hV (U.ι.image_mono hU), ← CommRingCat.comp_apply,
      ← CommRingCat.comp_apply, ← Scheme.Hom.appIso_hom_naturality]
    -- `homOfLE (U.ι.image_mono hU)` is the image of `homOfLE hU` under `U.ι.opensFunctor`, the
    -- unique morphism `U.ι ''ᵁ U₂ ⟶ U.ι ''ᵁ U₁` of the thin category of opens.
    rfl
  leibniz V U'' h x y x' y' hx hy := by
    have key {z : Γ(X, V)} {z' : Γ(U, U'')}
        (hz : (i ∣_ U).app U'' z' = ((i ⁻¹ᵁ U).ι ≫ a).appLE V _ h z) :=
      (i.morphismRestrict_app_appIso_hom_eq_appLE_iff h z ((U.ι.appIso U'').inv z')).1
        (by rwa [Iso.inv_hom_id_apply])
    rw [toLiftDerivationData_apply, toLiftDerivationData_apply, toLiftDerivationData_apply,
      D.isLocalLiftDerivation.leibniz V _
        ⟨U.ι_image_le U'', i.preimage_ι_image_le_of_morphismRestrict h⟩ x y _ _ (key hx) (key hy),
      map_add, map_mul, map_mul, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  map_appLE W V U'' h e s := by
    rw [toLiftDerivationData_apply, D.isLocalLiftDerivation.map_appLE, map_zero]

/-- The values of a derivation for the data restricted to `U`, re-indexed by the opens of `T'`
contained in `U`. -/
private noncomputable def ofLiftDerivationData
    (D : LiftDerivation (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f) : LocalLiftDerivationData i a U :=
  fun V U' x ↦ ((U.ι.appIso (U.ι ⁻¹ᵁ U'.val)).inv ≫
    T'.presheaf.map (homOfLE (U.ι_image_preimage_eq_self U'.property.1).ge).op)
      (D.val V ⟨U.ι ⁻¹ᵁ U'.val, i.morphismRestrict_preimage_ι_preimage_le U'.property.2⟩ x)

/-- The values of `ofLiftDerivationData D`. -/
private theorem ofLiftDerivationData_apply (D : LiftDerivation (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f)
    (V : X.Opens) (U') (x : Γ(X, V)) :
    ofLiftDerivationData D V U' x = ((U.ι.appIso (U.ι ⁻¹ᵁ U'.val)).inv ≫
      T'.presheaf.map (homOfLE (U.ι_image_preimage_eq_self U'.property.1).ge).op)
        (D.val V ⟨U.ι ⁻¹ᵁ U'.val, i.morphismRestrict_preimage_ι_preimage_le U'.property.2⟩ x) :=
  (rfl)

/-- A derivation for the data restricted to `U`, re-indexed by the opens of `T'` contained in `U`,
is a local derivation. -/
private theorem isLocalLiftDerivation_ofLiftDerivationData
    (D : LiftDerivation (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f) :
    IsLocalLiftDerivation i a f (ofLiftDerivationData D) where
  map_add V U' h x y := by
    simp only [ofLiftDerivationData_apply, D.isLiftDerivation.map_add, map_add]
  app_apply_eq_zero V U' h x := by
    have h' := i.morphismRestrict_preimage_ι_preimage_le (U := U) h.2
    have h0 := (i.morphismRestrict_app_appIso_hom_eq_appLE_iff h' 0
      ((U.ι.appIso _).inv (D.val V ⟨_, h'⟩ x))).1
        (by rw [Iso.inv_hom_id_apply, map_zero, D.isLiftDerivation.app_apply_eq_zero])
    rw [ofLiftDerivationData_apply, CommRingCat.comp_apply, Scheme.Hom.app_presheaf_map_apply, h0,
      map_zero, map_zero]
  apply_map {V V' U₁ U₂} h h' hV hU x := by
    simp only [ofLiftDerivationData_apply,
      D.isLiftDerivation.apply_map (i.morphismRestrict_preimage_ι_preimage_le h.2)
        (i.morphismRestrict_preimage_ι_preimage_le h'.2) hV (U.ι.preimage_mono hU),
      ← CommRingCat.comp_apply, Scheme.Hom.appIso_inv_naturality_assoc, Category.assoc,
      ← Functor.map_comp]
    -- Both composites are the unique morphism `U₂ ⟶ U.ι ''ᵁ U.ι ⁻¹ᵁ U₁` of the thin category of
    -- opens.
    rfl
  leibniz V U' h x y x' y' hx hy := by
    have hle := U.ι.image_preimage_le U'
    have h₂ : i ⁻¹ᵁ (U.ι ''ᵁ U.ι ⁻¹ᵁ U') ≤ a ⁻¹ᵁ V := (i.preimage_mono hle).trans h.2
    have h' := i.morphismRestrict_preimage_ι_preimage_le (U := U) h.2
    have key {z : Γ(X, V)} {z' : Γ(T', U')} (hz : i.app U' z' = a.appLE V _ h.2 z) :
        (i ∣_ U).app _ (U.ι.app U' z') = ((i ⁻¹ᵁ U).ι ≫ a).appLE V _ h' z := by
      rw [← Iso.inv_hom_id_apply (U.ι.appIso (U.ι ⁻¹ᵁ U')) (U.ι.app U' z'),
        i.morphismRestrict_app_appIso_hom_eq_appLE_iff, ← CommRingCat.comp_apply (U.ι.app U'),
        Scheme.Hom.app_appIso_inv]
      exact i.app_presheaf_map_eq_appLE hle h.2 h₂ hz
    rw [ofLiftDerivationData_apply, ofLiftDerivationData_apply, ofLiftDerivationData_apply,
      D.isLiftDerivation.leibniz V _ _ x y _ _ (key hx) (key hy), map_add, map_mul, map_mul,
      U.appIso_inv_map_app h.1, U.appIso_inv_map_app h.1]
  map_appLE W V U' h e s := by
    rw [ofLiftDerivationData_apply, D.isLiftDerivation.map_appLE, map_zero]

/-- **Local derivations over `U` are the derivations of the data restricted to `U`**: the local
derivations, indexed by the opens of `T'` contained in `U`, re-indexed by the opens of the scheme
`U`. -/
noncomputable def toLiftDerivation :
    LocalLiftDerivation i a f U ≃+ LiftDerivation (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f where
  toFun D := ⟨toLiftDerivationData D,
    (mem_liftDerivations _ _ _).2 (isLiftDerivation_toLiftDerivationData D)⟩
  invFun D := ⟨ofLiftDerivationData D,
    (mem_localLiftDerivations i a f).2 (isLocalLiftDerivation_ofLiftDerivationData D)⟩
  left_inv D := by
    refine ext fun V U' x ↦ ?_
    obtain ⟨U', hU', h⟩ := U'
    simp only [ofLiftDerivationData_apply, toLiftDerivationData_apply, CommRingCat.comp_apply,
      Iso.hom_inv_id_apply]
    exact (D.apply_map_self _ _ (U.ι_image_preimage_eq_self hU').ge x).symm
  right_inv D := by
    refine Subtype.ext (funext fun V ↦ funext fun U'' ↦ funext fun x ↦ ?_)
    obtain ⟨U'', h⟩ := U''
    have e := D.isLiftDerivation.apply_map (i.morphismRestrict_preimage_ι_preimage_le
      (i.preimage_ι_image_le_of_morphismRestrict h)) h le_rfl
      (U.ι.preimage_image_eq U'').ge x
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.id_apply] at e
    refine Eq.trans ?_ e.symm
    simp only [toLiftDerivationData_apply, ofLiftDerivationData_apply]
    -- Naturality of `U.ι.appIso` for the inclusion `U'' ≤ U.ι ⁻¹ᵁ U.ι ''ᵁ U''`.
    have hnat := Scheme.Hom.appIso_hom_naturality U.ι (homOfLE (U.ι.preimage_image_eq U'').ge).op
    simp only [Quiver.Hom.unop_op, Scheme.Hom.opensFunctor_map_homOfLE] at hnat
    rw [← CommRingCat.comp_apply, Category.assoc, hnat, Iso.inv_hom_id_assoc]
  map_add' D D' := Subtype.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ map_add _ _ _)

/-- The values of `toLiftDerivation D`. -/
@[simp]
theorem toLiftDerivation_apply (D : LocalLiftDerivation i a f U) (V : X.Opens) (U'')
    (x : Γ(X, V)) :
    (toLiftDerivation D).val V U'' x = (U.ι.appIso U''.val).hom
      (D.val V ⟨U.ι ''ᵁ U''.val, U.ι_image_le U''.val,
        i.preimage_ι_image_le_of_morphismRestrict U''.property⟩ x) :=
  (rfl)

/-- The values of `toLiftDerivation.symm D`. -/
@[simp]
theorem toLiftDerivation_symm_apply (D : LiftDerivation (i ∣_ U) ((i ⁻¹ᵁ U).ι ≫ a) f)
    (V : X.Opens) (U') (x : Γ(X, V)) :
    (toLiftDerivation.symm D).val V U' x = ((U.ι.appIso (U.ι ⁻¹ᵁ U'.val)).inv ≫
      T'.presheaf.map (homOfLE (U.ι_image_preimage_eq_self U'.property.1).ge).op)
        (D.val V ⟨U.ι ⁻¹ᵁ U'.val, i.morphismRestrict_preimage_ι_preimage_le U'.property.2⟩ x) :=
  (rfl)

end LocalLiftDerivation

end TauCeti.AlgebraicGeometry
