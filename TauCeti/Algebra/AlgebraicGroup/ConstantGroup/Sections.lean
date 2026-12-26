/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Scheme

/-!
# Sections of the constant group scheme

Let `G` be a finite group and `R` a commutative ring. The constant group scheme `Spec (G → R)` is
the disjoint union of its sections at the elements of `G`. This file makes this precise in terms of
points: the section at `g` is the open `TauCeti.ConstantGroup.deltaOpen R G g` where the indicator
function of `g` is invertible, these opens cover, and two different sections agree only over the
empty scheme.

## Main declarations

* `TauCeti.ConstantGroup.groupSchemeSection`: the homomorphism from `G` to the global sections of
  the constant group scheme.
* `TauCeti.ConstantGroup.deltaOpen`: the open of `Spec (G → R)` where the point is `g`, the basic
  open of the indicator function of `g` (`TauCeti.ConstantGroup.deltaOpen_def`).
* `TauCeti.ConstantGroup.iSup_deltaOpen`: these opens cover.
* `TauCeti.ConstantGroup.eq_comp_Spec_map_eval_of_preimage_deltaOpen_eq_top`: a morphism landing
  in the open of `g` factors through the section at `g`.
* `TauCeti.ConstantGroup.isEmpty_of_comp_Spec_eval_eq`: distinct sections are disjoint.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace TauCeti.ConstantGroup

universe u

variable (R : Type u) [CommRing R] (G : Type u) [Finite G]

/-- The open of the constant group scheme `Spec (G → R)` where the point is `g`. -/
noncomputable def deltaOpen (g : G) : (Spec (.of (coordinateRing R G))).Opens :=
  (Spec _).basicOpen ((Scheme.ΓSpecIso _).inv (delta R G g))

omit [Finite G] in
/-- `deltaOpen R G g` is the basic open of the indicator function of `g`. -/
theorem deltaOpen_def (g : G) :
    deltaOpen R G g = (Spec _).basicOpen ((Scheme.ΓSpecIso _).inv (delta R G g)) :=
  (rfl)

variable {R G} in
/-- A morphism to `Spec (G → R)` that lands in the open where the point is `g` factors through the
section at `g`. -/
theorem eq_comp_Spec_map_eval_of_preimage_deltaOpen_eq_top {T : Scheme.{u}}
    (b : T ⟶ Spec (.of (coordinateRing R G))) {g : G} (h : b ⁻¹ᵁ deltaOpen R G g = ⊤) :
    b = (b ≫ Spec.map (CommRingCat.ofHom (algebraMap R _))) ≫
      Spec.map (CommRingCat.ofHom (eval R G g).toRingHom) := by
  let ψ : CommRingCat.of (coordinateRing R G) ⟶ Γ(T, ⊤) := (Scheme.ΓSpecIso _).inv ≫ b.appTop
  have hu : IsUnit (ψ (delta R G g)) := by
    rw [deltaOpen_def, Scheme.preimage_basicOpen_top] at h
    exact T.toRingedSpace.isUnit_of_isUnit_germ ⊤ _ fun x hx ↦
      (T.toRingedSpace.mem_basicOpen _ x hx).mp (h.ge hx)
  have h₁ : ψ.hom (delta R G g) = 1 :=
    (IsIdempotentElem.iff_eq_one_of_isUnit hu).mp ((isIdempotentElem_delta R G g).map ψ.hom)
  have h₂ : CommRingCat.ofHom (eval R G g).toRingHom ≫
      CommRingCat.ofHom (algebraMap R (coordinateRing R G)) ≫ ψ = ψ :=
    CommRingCat.hom_ext (ringHom_eq_of_map_delta_eq_one h₁).symm
  refine ext_of_isAffine ?_
  rw [← cancel_epi (Scheme.ΓSpecIso _).inv]
  -- The left side is `ψ` by the definition of `ψ`.
  change ψ = _
  conv_lhs => rw [← h₂]
  simp only [ψ, Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]

variable {R G} in
/-- The sections of `Spec (G → R)` at distinct elements of `G` agree only over the empty scheme. -/
theorem isEmpty_of_comp_Spec_eval_eq {T : Scheme.{u}} (q : T ⟶ Spec (.of R)) {g h : G}
    (hgh : g ≠ h)
    (hq : q ≫ Spec.map (CommRingCat.ofHom (eval R G g).toRingHom) =
      q ≫ Spec.map (CommRingCat.ofHom (eval R G h).toRingHom)) : IsEmpty T := by
  have key (k : G) : (Scheme.ΓSpecIso _).inv ≫
      (q ≫ Spec.map (CommRingCat.ofHom (eval R G k).toRingHom)).appTop =
      CommRingCat.ofHom (eval R G k).toRingHom ≫ (Scheme.ΓSpecIso _).inv ≫ q.appTop := by
    simp only [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  have h₀ := (key g).symm.trans ((congrArg (fun a ↦ _ ≫ Scheme.Hom.appTop a) hq).trans (key h))
  have h₁ := congrArg (fun a ↦ a.hom (delta R G g)) h₀
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_delta_self, eval_delta_of_ne R G hgh.symm,
    map_one, map_zero] at h₁
  have h₂ : T.basicOpen (1 : Γ(T, ⊤)) = T.basicOpen (0 : Γ(T, ⊤)) := congrArg _ h₁
  rw [Scheme.basicOpen_one, Scheme.basicOpen_zero] at h₂
  exact ⟨fun x ↦ (h₂.le (TopologicalSpace.Opens.mem_top x)).elim⟩

/-- The opens where the point is `g`, for `g` in `G`, cover the constant group scheme. -/
theorem iSup_deltaOpen : ⨆ g, deltaOpen R G g = ⊤ := by
  have := Fintype.ofFinite G
  have h : ∑ g, delta R G g = 1 := (completeOrthogonalIdempotents_map_delta R G (.id _)).complete
  have h' : Ideal.span (Set.range fun g ↦ (Scheme.ΓSpecIso (.of (coordinateRing R G))).inv
      (delta R G g)) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← map_one (Scheme.ΓSpecIso (.of (coordinateRing R G))).inv.hom, ← h,
      map_sum]
    exact Ideal.sum_mem _ fun g _ ↦ Ideal.subset_span ⟨g, rfl⟩
  have h'' :=
    ((isAffineOpen_top (Spec (.of (coordinateRing R G)))).iSup_basicOpen_eq_self_iff).mpr h'
  rwa [iSup_range'] at h''

variable [Group G]

/-- The identity of a scheme `S`, as a morphism over `S` from the unit object, when `S` lies over
itself by the identity. It is stated for every scheme, and not only for `Spec R`, so that the kernel
does not unfold `Spec` when it checks the identities below. -/
private noncomputable def unitHom {S : Scheme.{u}} [S.Over S] (h : S ↘ S = 𝟙 S) :
    𝟙_ (Over S) ⟶ S.asOver S :=
  Over.homMk (𝟙 S) (by exact (Category.id_comp _).trans h)

/-- Precomposition with `unitHom` does not change the underlying morphism of schemes. -/
private theorem unitHom_comp_left {S : Scheme.{u}} [S.Over S] (h : S ↘ S = 𝟙 S) {X : Over S}
    (f : S.asOver S ⟶ X) : (unitHom h ≫ f).left = f.left := by
  rw [Over.comp_left]
  -- `(unitHom h).left` is the identity of `S`, the scheme underlying both objects.
  exact Category.id_comp f.left

/-- `Spec R` lies over itself by the identity. -/
private theorem over_self_eq_id : Spec (.of R) ↘ Spec (.of R) = 𝟙 (Spec (.of R)) :=
  Spec.map_id _

/-- The section of the constant group scheme of `G` over `Spec R` at an element of `G`, as a group
homomorphism from `G` to the global sections. -/
noncomputable def groupSchemeSection :
    G →* (𝟙_ (Over (Spec (.of R))) ⟶ (groupScheme R G).X) :=
  .mk' (fun g ↦ unitHom (over_self_eq_id R) ≫ groupSchemePointMulEquiv R G R (toPoints R G g))
    fun g h ↦ by rw [map_mul, map_mul, MonObj.comp_mul]

/-- The section at `g` is the spectrum of evaluation at `g`. -/
@[reassoc]
theorem groupSchemeSection_left (g : G) :
    (groupSchemeSection R G g).left ≫ eqToHom (groupScheme_X_left R G) =
      Spec.map (CommRingCat.ofHom (eval R G g).toRingHom) := by
  rw [groupSchemeSection, MonoidHom.mk'_apply, unitHom_comp_left,
    groupSchemePointMulEquiv_apply_left]
  simp

end TauCeti.ConstantGroup
