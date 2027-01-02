/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.Scheme.Opens
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Flat base change for the pushforward of quasi-coherent sheaves

Consider a commutative square of schemes `g' ≫ f = f' ≫ g`, with `g' : X' ⟶ X`, `f : X ⟶ S`,
`f' : X' ⟶ S'` and `g : S' ⟶ S`, and the base change morphism `g^* f_* M ⟶ f'_* g'^* M` of sheaves
of modules (`Scheme.Modules.pushforwardBaseChange`).

When the square is cartesian, `f` is quasi-compact and quasi-separated, `g` is flat and `M` is
quasi-coherent, the base change morphism is an isomorphism
(`Scheme.Modules.isIso_pushforwardBaseChange_app`). This is flat base change for the direct image
in degree zero. It suffices to check bijectivity on sections over the affine opens `W'` of `S'`
lying over affine opens `W` of `S`, since these form a basis
(`Scheme.Hom.isBasis_range_affineOpens_le_preimage`). There both sides are base changes of
`Γ(f⁻¹ W, M)` from `Γ(S, W)` to `Γ(S', W')`: the source because `f_* M` is quasi-coherent and
`W`, `W'` are affine (`Scheme.Hom.isBaseChange_pullbackSectionsLE`), and the target by flat
base change of sections over the quasi-compact quasi-separated open `f⁻¹ W`
(`Scheme.Hom.isBaseChange_pullbackSectionsLEBaseLinear_of_isQuasiSeparated`). The base change
morphism is compatible with both identifications, so it is bijective
(`IsBaseChange.bijective_iff_of_comp_eq`).

If `f` is affine, the comparison is an isomorphism for arbitrary cartesian base change
(`Scheme.Modules.isIso_pushforwardBaseChange_app_of_isAffineHom`).

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.bijective_pushforwardBaseChange_app_app`: flat base change on
  the sections over an affine open lying over an affine open;
* `AlgebraicGeometry.Scheme.Modules.isIso_pushforwardBaseChange_app`: **flat base change**, the
  base change morphism `g^* f_* M ⟶ f'_* g'^* M` is an isomorphism for quasi-compact
  quasi-separated `f`, flat `g` and quasi-coherent `M`;
* `AlgebraicGeometry.Scheme.Modules.isIso_pushforwardBaseChange_app_of_isAffineHom`: arbitrary
  cartesian base change for an affine morphism and a quasi-coherent module;
* `AlgebraicGeometry.Scheme.Modules.isIso_pullbackPushforwardAdjunction_counit_app_of_mono`: the
  counit `f^* f_* M ⟶ M` is an isomorphism for a flat quasi-compact monomorphism `f` and
  quasi-coherent `M`;
* `CategoryTheory.CommSq.isBaseChange_pullbackSectionsLE_of_isIso_pushforwardBaseChange`:
  in a commutative square, if `f_* M` is quasi-coherent and the base change morphism of `M` is an
  isomorphism on the sections over an affine open `W' ⊆ g⁻¹ W`, with `W` affine, then
  `Γ(f'⁻¹ W', g'^* M)` is the base change of `Γ(f⁻¹ W, M)`;
* `CategoryTheory.IsPullback.pullbackPushforwardUnitIso`: the resulting isomorphism
  `g^* f_* 𝒪_X ≅ f'_* 𝒪_X'` for affine `f`, compatible with the maps from the structure sheaves,
  and sending a pulled-back section of `f_* 𝒪_X` to the pullback of functions along `g'`
  (`CategoryTheory.IsPullback.pullbackPushforwardUnitIso_hom_app_pullbackSectionsLE`).

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3.
* [The Stacks Project, Lemma 30.5.2](https://stacks.math.columbia.edu/tag/02KH).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}

private theorem bijective_pushforwardBaseChange_app_app_aux (H : IsPullback g' f' f g)
    [QuasiCompact f] [QuasiSeparated f] (M : X.Modules) [M.IsQuasicoherent] {W : S.Opens}
    (hW : IsAffineOpen W) {W' : S'.Opens} (hW' : IsAffineOpen W') (h : W' ≤ g ⁻¹ᵁ W)
    (hbase : IsAffineOpen (f ⁻¹ᵁ W) ∨ Flat g) :
    Function.Bijective (((pushforwardBaseChange H.toCommSq).app M).app W') := by
  -- Both sides are base changes of `Γ(f⁻¹ W, M) = Γ(W, f_* M)` from `Γ(S, W)` to `Γ(S', W')`,
  -- and the base change morphism is compatible with the two base-change maps. First the
  -- source, by base change of sections over the affine opens `W' ≤ g⁻¹ W`.
  let N := (pushforward f).obj M
  let : Algebra Γ(S, W) Γ(S', W') := (g.appLE W W' h).hom.toAlgebra
  let : Module Γ(S, W) Γ((pullback g).obj N, W') := Module.compHom _ (algebraMap Γ(S, W) Γ(S', W'))
  have : IsScalarTower Γ(S, W) Γ(S', W') Γ((pullback g).obj N, W') :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let α : Γ(N, W) →ₗ[Γ(S, W)] Γ((pullback g).obj N, W') :=
    { toFun := g.pullbackSectionsLE N W W' h
      map_add' := map_add _
      map_smul' := (g.pullbackSectionsLE N W W' h).map_smulₛₗ }
  have hα := g.isBaseChange_pullbackSectionsLE N hW hW' h (fun _ ↦ rfl) α fun _ ↦ rfl
  -- Pullback on the source scheme uses the composite scalar actions on its sections.
  have hUY := Scheme.Hom.preimage_eq_preimage_inf_of_comp_eq H.w h
  let : Module Γ(S, W) Γ(M, f ⁻¹ᵁ W) := (inferInstance : Module Γ(S, W) Γ(N, W))
  let : Algebra Γ(S, W) Γ(X, f ⁻¹ᵁ W) := (f.appLE W (f ⁻¹ᵁ W) le_rfl).hom.toAlgebra
  have : IsScalarTower Γ(S, W) Γ(X, f ⁻¹ᵁ W) Γ(M, f ⁻¹ᵁ W) := .of_algebraMap_smul fun r m ↦ by
    rw [RingHom.algebraMap_toAlgebra, Scheme.Hom.appLE_eq_app]
    rfl
  let : Module Γ(S', W') Γ((pullback g').obj M, f' ⁻¹ᵁ W') :=
    (inferInstance : Module Γ(S', W') Γ((pushforward f').obj ((pullback g').obj M), W'))
  let : Algebra Γ(S', W') Γ(X', f' ⁻¹ᵁ W') := (f'.appLE W' (f' ⁻¹ᵁ W') le_rfl).hom.toAlgebra
  have : IsScalarTower Γ(S', W') Γ(X', f' ⁻¹ᵁ W') Γ((pullback g').obj M, f' ⁻¹ᵁ W') :=
    .of_algebraMap_smul fun r m ↦ by
      rw [RingHom.algebraMap_toAlgebra, Scheme.Hom.appLE_eq_app]
      rfl
  let : Module Γ(S, W) Γ((pullback g').obj M, f' ⁻¹ᵁ W') :=
    Module.compHom _ (algebraMap Γ(S, W) Γ(S', W'))
  have : IsScalarTower Γ(S, W) Γ(S', W') Γ((pullback g').obj M, f' ⁻¹ᵁ W') :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have hβ : IsBaseChange Γ(S', W') (Scheme.Hom.pullbackSectionsLEBaseLinear g' M H.toCommSq h
      (UX := f ⁻¹ᵁ W) le_rfl (hUY.le.trans inf_le_left) (hUY.le.trans inf_le_right)) := by
    rcases hbase with hAffine | hFlat
    · exact Scheme.Hom.isBaseChange_pullbackSectionsLEBaseLinear g' M H hW hW' h le_rfl hAffine hUY
    · exact Scheme.Hom.isBaseChange_pullbackSectionsLEBaseLinear_of_isQuasiSeparated g' M H
        hW hW' h le_rfl (f.isCompact_preimage hW.isCompact)
        (f.isQuasiSeparated_preimage hW.isQuasiSeparated) hUY
  -- The base change map on sections over `W'` is linear over `Γ(S', W')` and compatible with
  -- the two pullbacks of sections. Pushforward sections over `W'` are definitionally sections
  -- over `f' ⁻¹ᵁ W'`, so we write the codomain of `φ` in this form to match `hβ`.
  let φ : Γ((pullback g).obj N, W') →ₗ[Γ(S', W')]
      Γ((pullback g').obj M, f' ⁻¹ᵁ W') :=
    ((pushforwardBaseChange H.toCommSq).app M).appₗ W'
  rw [← Hom.coe_appₗ]
  exact (hα.bijective_iff_of_comp_eq φ fun s ↦ (Hom.appₗ_apply _ W' _).trans
    ((pushforwardBaseChange_app_app_pullbackSectionsLE H.toCommSq M W W' h s).trans
      (Scheme.Hom.pullbackSectionsLEBaseLinear_apply g' M _ h _ _ _ s).symm)).mpr hβ

/-- **Flat base change on sections over affine opens.** For a cartesian square
`g' ≫ f = f' ≫ g` with `f` quasi-compact and quasi-separated and `g` flat, a quasi-coherent sheaf
`M` on `X`, and affine opens `W` of `S` and `W' ⊆ g⁻¹ W` of `S'`, the base change morphism is
bijective on the sections over `W'`. -/
theorem bijective_pushforwardBaseChange_app_app (H : IsPullback g' f' f g) [QuasiCompact f]
    [QuasiSeparated f] [Flat g] (M : X.Modules) [M.IsQuasicoherent] {W : S.Opens}
    (hW : IsAffineOpen W) {W' : S'.Opens} (hW' : IsAffineOpen W') (h : W' ≤ g ⁻¹ᵁ W) :
    Function.Bijective (((pushforwardBaseChange H.toCommSq).app M).app W') :=
  bijective_pushforwardBaseChange_app_app_aux H M hW hW' h (.inr inferInstance)


/-- **Flat base change for the direct image of a quasi-coherent sheaf.** For a cartesian square
of schemes `g' ≫ f = f' ≫ g`, with `f : X ⟶ S` quasi-compact and quasi-separated and `g : S' ⟶ S`
flat, and a quasi-coherent sheaf `M` on `X`, the base change morphism
`g^* f_* M ⟶ f'_* g'^* M` is an isomorphism. -/
theorem isIso_pushforwardBaseChange_app (H : IsPullback g' f' f g) [QuasiCompact f]
    [QuasiSeparated f] [Flat g] (M : X.Modules) [M.IsQuasicoherent] :
    IsIso ((pushforwardBaseChange H.toCommSq).app M) :=
  Hom.isIso_of_isBasis _ g.isBasis_range_affineOpens_le_preimage fun i ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (bijective_pushforwardBaseChange_app_app H M i.val.2.property i.val.1.property i.property)

/-- The direct image of a quasi-coherent sheaf along an affine morphism commutes with arbitrary
base change. -/
theorem isIso_pushforwardBaseChange_app_of_isAffineHom (H : IsPullback g' f' f g) [IsAffineHom f]
    (M : X.Modules) [M.IsQuasicoherent] : IsIso ((pushforwardBaseChange H.toCommSq).app M) := by
  have := IsSeparated.of_isAffineHom (f := f)
  exact Hom.isIso_of_isBasis _ g.isBasis_range_affineOpens_le_preimage fun i ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (bijective_pushforwardBaseChange_app_app_aux H M i.val.2.property i.val.1.property i.property
        (.inl (i.val.2.property.preimage f)))

/-- For a flat quasi-compact monomorphism `f`, for instance the embedding of a generic fibre, the
counit `f^* f_* M ⟶ M` is an isomorphism at every quasi-coherent `M`. -/
theorem isIso_pullbackPushforwardAdjunction_counit_app_of_mono (f : X ⟶ S) [Mono f] [Flat f]
    [QuasiCompact f] (M : X.Modules) [M.IsQuasicoherent] :
    IsIso ((pullbackPushforwardAdjunction f).counit.app M) := by
  -- This is flat base change along the cartesian square of `f` with itself, whose other two sides
  -- are identities.
  have H : IsPullback (𝟙 X) (𝟙 X) f f := IsKernelPair.id_of_mono f
  have := isIso_pushforwardBaseChange_app H M
  have := (pullbackPushforwardAdjunction (𝟙 X)).isEquivalence_right_of_isEquivalence_left
  have h := pullback_map_pushforwardBaseChange_app_comp_counit H.toCommSq M
  rw [← Iso.app_inv, ← IsIso.inv_comp_eq] at h
  have : IsIso ((pullback (𝟙 X)).map ((pullbackPushforwardAdjunction f).counit.app M)) :=
    h ▸ inferInstance
  exact isIso_of_reflects_iso _ (pullback (𝟙 X))

/-- **Base change of sections from base change of the direct image.** For a commutative square
`g' ≫ f = f' ≫ g` let `M` be a sheaf of modules on `X` with quasi-coherent direct image `f_* M`, and
let `W ⊆ S` and `W' ⊆ g⁻¹ W` be affine opens. If the base change morphism `g^* f_* M ⟶ f'_* g'^* M`
is an isomorphism on the sections over `W'`, then pull-back of sections makes `Γ(f'⁻¹ W', g'^* M)`
the base change of `Γ(f⁻¹ W, M)` along `Γ(W, 𝒪_S) → Γ(W', 𝒪_S')`. The module structures and the
linear map `ρ` are given by the caller, with the equations `hA`, `hM`, `hM'`, `hρ` that say what
they are. -/
theorem _root_.CategoryTheory.CommSq.isBaseChange_pullbackSectionsLE_of_isIso_pushforwardBaseChange
    (H : CommSq g' f' f g) (M : X.Modules) [((pushforward f).obj M).IsQuasicoherent] {W : S.Opens}
    (hW : IsAffineOpen W) {W' : S'.Opens} (hW' : IsAffineOpen W') (h : W' ≤ g ⁻¹ᵁ W)
    [IsIso (((pushforwardBaseChange H).app M).app W')]
    [Algebra Γ(S, W) Γ(S', W')] (hA : ∀ r, algebraMap Γ(S, W) Γ(S', W') r = g.appLE W W' h r)
    [Module Γ(S, W) Γ(M, f ⁻¹ᵁ W)] [Module Γ(S, W) Γ((pullback g').obj M, f' ⁻¹ᵁ W')]
    [Module Γ(S', W') Γ((pullback g').obj M, f' ⁻¹ᵁ W')]
    [IsScalarTower Γ(S, W) Γ(S', W') Γ((pullback g').obj M, f' ⁻¹ᵁ W')]
    (hM : ∀ (r : Γ(S, W)) (m : Γ(M, f ⁻¹ᵁ W)), r • m = f.app W r • m)
    (hM' : ∀ (r : Γ(S', W')) (m : Γ((pullback g').obj M, f' ⁻¹ᵁ W')), r • m = f'.app W' r • m)
    (ρ : Γ(M, f ⁻¹ᵁ W) →ₗ[Γ(S, W)] Γ((pullback g').obj M, f' ⁻¹ᵁ W'))
    (hρ : ∀ m, ρ m = g'.pullbackSectionsLE M (f ⁻¹ᵁ W) (f' ⁻¹ᵁ W')
      (H.preimage_le_preimage_of_le h) m) :
    IsBaseChange Γ(S', W') ρ := by
  -- This is the comparison in `bijective_pushforwardBaseChange_app_app_aux`, used in the reverse
  -- direction: there base change of both sides shows that the base change morphism is bijective.
  -- Sections of `f_* M` over `W` are sections of `M` over `f⁻¹ W`, with `Γ(S, W)` acting through
  -- `f.app W`, by definition of the direct image; and the same for `f'`.
  obtain rfl : ‹Module Γ(S, W) Γ(M, f ⁻¹ᵁ W)› =
    (inferInstance : Module Γ(S, W) Γ((pushforward f).obj M, W)) := Module.ext' _ _ hM
  obtain rfl : ‹Module Γ(S', W') Γ((pullback g').obj M, f' ⁻¹ᵁ W')› =
    (inferInstance : Module Γ(S', W') Γ((pushforward f').obj ((pullback g').obj M), W')) :=
    Module.ext' _ _ hM'
  let : Module Γ(S, W) Γ((pushforward f').obj ((pullback g').obj M), W') :=
    ‹Module Γ(S, W) Γ((pullback g').obj M, f' ⁻¹ᵁ W')›
  have : IsScalarTower Γ(S, W) Γ(S', W') Γ((pushforward f').obj ((pullback g').obj M), W') := by
    assumption
  exact g.isBaseChange_app_pullbackSectionsLE_of_isIso ((pushforward f).obj M)
    (N := (pushforward f').obj ((pullback g').obj M))
    ((pushforwardBaseChange H).app M) hW hW' h hA ρ fun m ↦
      (hρ m).trans (pushforwardBaseChange_app_app_pullbackSectionsLE H M W W' h m).symm

end AlgebraicGeometry.Scheme.Modules

namespace CategoryTheory.IsPullback

open AlgebraicGeometry.Scheme.Modules

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}

/-- The direct image of the structure sheaf along an affine morphism commutes with arbitrary
cartesian base change: `g^* f_* 𝒪_X ≅ f'_* 𝒪_X'`. -/
def pullbackPushforwardUnitIso (H : IsPullback g' f' f g) [IsAffineHom f] :
    (pullback g).obj ((pushforward f).obj (𝟙_ X.Modules)) ≅ (pushforward f').obj (𝟙_ X'.Modules) :=
  haveI := isIso_pushforwardBaseChange_app_of_isAffineHom H (𝟙_ X.Modules)
  asIso ((pushforwardBaseChange H.toCommSq).app (𝟙_ X.Modules)) ≪≫
    (pushforward f').mapIso (pullbackObjUnitIso g')

/-- The isomorphism `pullbackPushforwardUnitIso` is the base change morphism followed by the direct
image of `g'^* 𝒪_X ≅ 𝒪_X'`. -/
theorem pullbackPushforwardUnitIso_hom (H : IsPullback g' f' f g) [IsAffineHom f] :
    H.pullbackPushforwardUnitIso.hom = (pushforwardBaseChange H.toCommSq).app (𝟙_ X.Modules) ≫
      (pushforward f').map (pullbackObjUnitIso g').hom :=
  (rfl)

/-- The isomorphism `pullbackPushforwardUnitIso` sends the pullback along `g` of a function `s` on
`f⁻¹ W`, viewed as a section of `f_* 𝒪_X` over an open `W` of `S` and restricted to an open
`W' ≤ g⁻¹ W` of `S'`, to the pullback of `s` along `g'`, as a function on `f'⁻¹ W'`. -/
theorem pullbackPushforwardUnitIso_hom_app_pullbackSectionsLE (H : IsPullback g' f' f g)
    [IsAffineHom f] {W : S.Opens} {W' : S'.Opens} (h : W' ≤ g ⁻¹ᵁ W)
    (s : Γ((pushforward f).obj (𝟙_ X.Modules), W)) :
    H.pullbackPushforwardUnitIso.hom.app W' (g.pullbackSectionsLE _ W W' h s) =
      g'.appLE (f ⁻¹ᵁ W) (f' ⁻¹ᵁ W')
        (by rw [← Scheme.Hom.comp_preimage, H.w, Scheme.Hom.comp_preimage];
            exact f'.preimage_mono h) s := by
  have e₁ := pushforwardBaseChange_app_app_pullbackSectionsLE H.toCommSq (𝟙_ X.Modules) W W' h s
  have e₂ := g'.pullbackObjUnitIso_hom_app_pullbackSectionsLE (f ⁻¹ᵁ W) (f' ⁻¹ᵁ W')
    (by rw [← Scheme.Hom.comp_preimage, H.w, Scheme.Hom.comp_preimage];
        exact f'.preimage_mono h) s
  exact (congrArg (fun φ ↦ φ.app W' (g.pullbackSectionsLE _ W W' h s))
    H.pullbackPushforwardUnitIso_hom).trans
    ((congrArg (fun y ↦ (pullbackObjUnitIso g').hom.app _ y) e₁).trans e₂)

/-- The isomorphism `pullbackPushforwardUnitIso` is compatible with the structure maps
`𝒪 ⟶ f_* 𝒪` and `𝒪 ⟶ f'_* 𝒪`. -/
@[reassoc (attr := simp), simp]
theorem pullback_map_unitToPushforwardObjUnit_comp_pullbackPushforwardUnitIso_hom
    (H : IsPullback g' f' f g) [IsAffineHom f] :
    (pullback g).map (Y := (pushforward f).obj (𝟙_ X.Modules))
        (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) ≫
        H.pullbackPushforwardUnitIso.hom =
      (pullbackObjUnitIso g).hom ≫
        SheafOfModules.unitToPushforwardObjUnit f'.toRingCatSheafHom := by
  rw [H.pullbackPushforwardUnitIso_hom]
  exact H.toCommSq.pullback_map_unitToPushforwardObjUnit_comp_pushforwardBaseChange

end CategoryTheory.IsPullback
