/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Twisted.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated

/-!
# Base change of the functions on the nonvanishing locus of a section of a line bundle

Let `f : X ⟶ S` be quasi-compact and quasi-separated, and let `f' : X' ⟶ S'`, `g : S' ⟶ S` and
`g' : X' ⟶ X` form a commutative square with it. Let `L` be an invertible sheaf on `X`, `W ⊆ S` and
`W' ⊆ g⁻¹ W` affine opens with `f'⁻¹ W'` quasi-compact and quasi-separated, and `s` a section of `L`
over `f⁻¹ W`, with nonvanishing locus `X_s`. Suppose that for infinitely many `n` the base change
morphism `g^* f_* Lⁿ ⟶ f'_* g'^* Lⁿ` is an isomorphism on the sections over `W'`. Then the functions
on `f'⁻¹ W' ∩ g'⁻¹ X_s` are the base change along `Γ(W, 𝒪_S) → Γ(W', 𝒪_S')` of the functions on
`X_s`: the square of rings is a pushout.

The open `X_s` need not be affine, and the square of schemes need not be cartesian: all that is used
of it is the hypothesis on the direct images. When the square is cartesian and `X_s` is affine the
statement holds without that hypothesis.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isBaseChange_pullbackSectionsLE_nonvanishingLocus_of_isIso`:
  for `F` quasi-coherent, if the base change morphism of `F ⊗ Lⁿ` is an isomorphism on the sections
  over `W'` for infinitely many `n`, the sections of `g'^* F` over `f'⁻¹ W' ∩ g'⁻¹ X_s` are the base
  change of the sections of `F` over `X_s`.
* `AlgebraicGeometry.Scheme.Modules.isPushout_appLE_nonvanishingLocus`: the case `F = 𝒪_X`, as a
  pushout of commutative rings.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Lemma II.5.14, for the sections over
  `X_s`, and Theorem III.12.11, for a criterion under which the direct images commute with base
  change.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace TauCeti

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}

variable [QuasiCompact f] [QuasiSeparated f] (L : X.Modules)
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]

/-- **Base change of the sections over a nonvanishing locus, from the direct images of the twists.**
Let `f` be quasi-compact and quasi-separated in a commutative square `g' ≫ f = f' ≫ g`, let `F` be
quasi-coherent and `L` invertible on `X`, and let `W ⊆ S` and `W' ⊆ g⁻¹ W` be affine opens such that
`f'⁻¹ W'` is quasi-compact and quasi-separated. Suppose that for infinitely many `n` the base change
morphism `g^* f_* (F ⊗ Lⁿ) ⟶ f'_* g'^* (F ⊗ Lⁿ)` is an isomorphism on the sections over `W'`. Let
`s` be a section of `L` over `f⁻¹ W`, with nonvanishing locus `X_s`. Then pull-back of sections
makes `Γ(f'⁻¹ W' ∩ g'⁻¹ X_s, g'^* F)` the base change of `Γ(X_s, F)` along
`Γ(W, 𝒪_S) → Γ(W', 𝒪_S')`. The module structures and the linear map `ρ` are given by the caller,
with the equations `hA`, `hF`, `hF'`, `hρ` that say what they are. -/
theorem isBaseChange_pullbackSectionsLE_nonvanishingLocus_of_isIso (H : CommSq g' f' f g)
    (F : X.Modules) [F.IsQuasicoherent] {W : S.Opens} (hW : IsAffineOpen W) {W' : S'.Opens}
    (hW' : IsAffineOpen W') (hc : IsCompact (f' ⁻¹ᵁ W' : Set X'))
    (hqs : IsQuasiSeparated (f' ⁻¹ᵁ W' : Set X')) (h : W' ≤ g ⁻¹ᵁ W)
    (hL : ∃ᶠ n in Filter.atTop, IsIso (((pushforwardBaseChange H).app (F ⊗ tensorPow L n)).app W'))
    (s : Γ(L, f ⁻¹ᵁ W)) {V : X'.Opens} (hV : V = f' ⁻¹ᵁ W' ⊓ g' ⁻¹ᵁ L.nonvanishingLocus s)
    [Algebra Γ(S, W) Γ(S', W')] (hA : ∀ r, algebraMap Γ(S, W) Γ(S', W') r = g.appLE W W' h r)
    [Module Γ(S, W) Γ(F, L.nonvanishingLocus s)] [Module Γ(S, W) Γ((pullback g').obj F, V)]
    [Module Γ(S', W') Γ((pullback g').obj F, V)]
    [IsScalarTower Γ(S, W) Γ(S', W') Γ((pullback g').obj F, V)]
    (hF : ∀ (r : Γ(S, W)) (m : Γ(F, L.nonvanishingLocus s)),
      r • m = f.appLE W _ (L.nonvanishingLocus_le s) r • m)
    (hF' : ∀ (r : Γ(S', W')) (m : Γ((pullback g').obj F, V)),
      r • m = f'.appLE W' V (hV.trans_le inf_le_left) r • m)
    (ρ : Γ(F, L.nonvanishingLocus s) →ₗ[Γ(S, W)] Γ((pullback g').obj F, V))
    (hρ : ∀ m, ρ m = g'.pullbackSectionsLE F _ V (hV.trans_le inf_le_right) m) :
    IsBaseChange Γ(S', W') ρ := by
  have hle := H.preimage_le_preimage_of_le h
  have hV' := hV.trans (g'.nonvanishingLocus_pullbackSectionsLE hle s).symm
  obtain rfl : ‹Algebra Γ(S, W) Γ(S', W')› = (g.appLE W W' h).hom.toAlgebra :=
    Algebra.algebra_ext _ _ hA
  let := (g.appLE W W' h).hom.toAlgebra
  let := (f.appLE W (f ⁻¹ᵁ W) le_rfl).hom.toAlgebra
  let := (f'.appLE W' (f' ⁻¹ᵁ W') le_rfl).hom.toAlgebra
  -- Functions on `W` and on `W'` act on the sections of the twists through `f` and `f'`; the
  -- equations closed by `rfl` below are these definitions.
  let (n : ℕ) : Module Γ(S, W) Γ(F ⊗ tensorPow L n, f ⁻¹ᵁ W) := Module.compHom _ (f.app W).hom
  let (n : ℕ) : Module Γ(S', W') Γ((pullback g').obj (F ⊗ tensorPow L n), f' ⁻¹ᵁ W') :=
    Module.compHom _ (f'.app W').hom
  let (n : ℕ) : Module Γ(S, W) Γ((pullback g').obj (F ⊗ tensorPow L n), f' ⁻¹ᵁ W') :=
    Module.compHom _ (g.appLE W W' h).hom
  have (n : ℕ) : IsScalarTower Γ(S, W) Γ(S', W')
      Γ((pullback g').obj (F ⊗ tensorPow L n), f' ⁻¹ᵁ W') := .of_compHom _ _ _
  have (n : ℕ) : IsScalarTower Γ(S, W) Γ(X, f ⁻¹ᵁ W) Γ(F ⊗ tensorPow L n, f ⁻¹ᵁ W) :=
    .of_algebraMap_smul fun _ _ ↦ by rw [RingHom.algebraMap_toAlgebra, Scheme.Hom.appLE_eq_app]; rfl
  have (n : ℕ) : IsScalarTower Γ(S', W') Γ(X', f' ⁻¹ᵁ W')
      Γ((pullback g').obj (F ⊗ tensorPow L n), f' ⁻¹ᵁ W') :=
    .of_algebraMap_smul fun _ _ ↦ by rw [RingHom.algebraMap_toAlgebra, Scheme.Hom.appLE_eq_app]; rfl
  let ρ₀ (n : ℕ) :=
    Scheme.Hom.pullbackSectionsLEBaseLinear g' (F ⊗ tensorPow L n) H h le_rfl hle le_rfl
  have hρ₀ (n : ℕ) :=
    Scheme.Hom.pullbackSectionsLEBaseLinear_apply g' (F ⊗ tensorPow L n) H h le_rfl hle le_rfl
  -- `f.appLE` and `f'.appLE` are by definition `f.app` and `f'.app` followed by restriction.
  refine g'.isBaseChange_pullbackSectionsLE_nonvanishingLocus F
    (f.isCompact_preimage hW.isCompact) (f.isQuasiSeparated_preimage hW.isQuasiSeparated) hle
    hc hqs s (f.app W).hom (f'.app W').hom
    (hL.mono fun n hn ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, ρ₀ n, hρ₀ n, ?_⟩) hV' hF hF' ρ hρ
  exact H.isBaseChange_pullbackSectionsLE_of_isIso_pushforwardBaseChange _ hW hW' h
    hA (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (ρ₀ n) (hρ₀ n)

/-- **Base change of the functions on a nonvanishing locus, from the direct images of the powers.**
Let `f` be quasi-compact and quasi-separated in a commutative square `g' ≫ f = f' ≫ g`, let `L` be
invertible on `X`, and let `W ⊆ S` and `W' ⊆ g⁻¹ W` be affine opens such that `f'⁻¹ W'` is
quasi-compact and quasi-separated. Suppose that for infinitely many `n` the base change morphism
`g^* f_* Lⁿ ⟶ f'_* g'^* Lⁿ` is an isomorphism on the sections over `W'`. Let `s` be a section of `L`
over `f⁻¹ W` with nonvanishing locus `X_s`, and `V = f'⁻¹ W' ∩ g'⁻¹ X_s`. Then the square of the
ring homomorphisms from `Γ(W, 𝒪_S)` to `Γ(W', 𝒪_S')` and `Γ(X_s, 𝒪_X)`, and from these to
`Γ(V, 𝒪_X')`, is a pushout. -/
theorem isPushout_appLE_nonvanishingLocus (H : CommSq g' f' f g) {W : S.Opens}
    (hW : IsAffineOpen W) {W' : S'.Opens} (hW' : IsAffineOpen W')
    (hc : IsCompact (f' ⁻¹ᵁ W' : Set X')) (hqs : IsQuasiSeparated (f' ⁻¹ᵁ W' : Set X'))
    (h : W' ≤ g ⁻¹ᵁ W)
    (hL : ∃ᶠ n in Filter.atTop, IsIso (((pushforwardBaseChange H).app (tensorPow L n)).app W'))
    (s : Γ(L, f ⁻¹ᵁ W)) {V : X'.Opens} (hV : V = f' ⁻¹ᵁ W' ⊓ g' ⁻¹ᵁ L.nonvanishingLocus s) :
    IsPushout (g.appLE W W' h) (f.appLE W (L.nonvanishingLocus s) (L.nonvanishingLocus_le s))
      (f'.appLE W' V (hV.trans_le inf_le_left))
      (g'.appLE (L.nonvanishingLocus s) V (hV.trans_le inf_le_right)) := by
  let D := L.nonvanishingLocus s
  have hD : D ≤ f ⁻¹ᵁ W := L.nonvanishingLocus_le s
  have hVf : V ≤ f' ⁻¹ᵁ W' := hV.trans_le inf_le_left
  have hVg : V ≤ g' ⁻¹ᵁ D := hV.trans_le inf_le_right
  algebraize [(g.appLE W W' h).hom, (f.appLE W D hD).hom, (f'.appLE W' V hVf).hom,
    (g'.appLE D V hVg).hom, (f'.appLE W' V hVf).hom.comp (g.appLE W W' h).hom]
  have : IsScalarTower Γ(S, W) Γ(X, D) Γ(X', V) :=
    .of_algebraMap_eq' congr($(H.appLE_comp_appLE_eq W D W' V hVg hD hVf h).hom).symm
  -- Functions act on sections through `f` and `f'`; the equations closed by `rfl` are definitions.
  let : Module Γ(S', W') Γ((pullback g').obj (𝟙_ X.Modules), V) :=
    Module.compHom _ (f'.appLE W' V hVf).hom
  let : Module Γ(S, W) Γ((pullback g').obj (𝟙_ X.Modules), V) :=
    Module.compHom _ (g.appLE W W' h).hom
  have : IsScalarTower Γ(S, W) Γ(S', W') Γ((pullback g').obj (𝟙_ X.Modules), V) :=
    .of_compHom _ _ _
  have : IsScalarTower Γ(S', W') Γ(X', V) Γ((pullback g').obj (𝟙_ X.Modules), V) :=
    .of_compHom _ _ _
  let : Module Γ(S, W) Γ(𝟙_ X.Modules, D) := Module.compHom _ (f.appLE W D hD).hom
  have : IsScalarTower Γ(S, W) Γ(X, D) Γ(𝟙_ X.Modules, D) := .of_compHom _ _ _
  -- The component of `β` at a sheaf is by definition its base change morphism on the sections over
  -- `W'`; naturality in the sheaf gives `hn` for `𝟙_ ⊗ Lⁿ` in place of `Lⁿ`.
  let β := Functor.whiskerRight (pushforwardBaseChange H)
    (toPresheaf S' ⋙ (CategoryTheory.evaluation _ _).obj (op W'))
  have hρ₀ := Scheme.Hom.pullbackSectionsLEBaseLinear_apply g' (𝟙_ X.Modules) H h hD hVg hVf
  have hρ := isBaseChange_pullbackSectionsLE_nonvanishingLocus_of_isIso L H (𝟙_ X.Modules) hW hW'
    hc hqs h (hL.mono fun n hn ↦ (NatTrans.isIso_app_iff_of_iso β (λ_ (tensorPow L n))).mpr hn)
    s hV (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _ hρ₀
  -- By definition sections of the unit are functions, on which functions act by multiplication.
  let u (Z : Scheme.{u}) (U : Z.Opens) : Γ(𝟙_ Z.Modules, U) ≃ₗ[Γ(Z, U)] Γ(Z, U) :=
    LinearEquiv.refl Γ(Z, U) _
  let e := (sectionsLinearEquiv (pullbackObjUnitIso g') V).trans (u X' V)
  exact CommRingCat.isPushout_iff_isPushout.mpr ⟨(IsBaseChange.iff_of_equiv_comm
    ((u X D).restrictScalars Γ(S, W)) (e.restrictScalars Γ(S', W')) (LinearMap.ext fun x ↦
      ((congrArg e (hρ₀ x)).trans ((sectionsLinearEquiv_apply _ V _).trans
        (g'.pullbackObjUnitIso_hom_app_pullbackSectionsLE D V hVg x))).symm)).mp hρ⟩

end

end AlgebraicGeometry.Scheme.Modules
