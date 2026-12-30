/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Ample
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.FinitePresentation
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Lifting

/-!
# The resolution property of a scheme

A scheme `X` has the resolution property if every finitely presented `𝒪_X`-module is a quotient of a
finite locally free one. On a quasi-compact quasi-separated scheme the finite locally free sheaves
then generate all quasi-coherent sheaves of finite type.

The property forces the diagonal of a quasi-compact quasi-separated scheme to be affine. For affine
opens `U` and `V`, choose a finite locally free sheaf `E` and a morphism `φ : E ⟶ 𝒪_X` with values
in the functions vanishing outside `V`, such that `φ s = 1` for some section `s` of `E` over `V`.
Over `U ⊓ V`, the section `s` is a combination `∑ gᵢ eᵢ` of sections `eᵢ` of `E` over the affine
open `U`. The functions `φ eᵢ` on `U` have affine nonvanishing loci contained in `U ⊓ V`, and they
generate the unit ideal there, so `U ⊓ V` is affine.

## Main definitions

* `AlgebraicGeometry.Scheme.HasResolutionProperty`: the resolution property.

## Main results

* `AlgebraicGeometry.Scheme.hasResolutionProperty_iff_forall_isFiniteType`: on a quasi-compact
  quasi-separated scheme, the resolution property says that every quasi-coherent sheaf of finite
  type is a quotient of a finite locally free one.
* `AlgebraicGeometry.Scheme.HasResolutionProperty.isAffineHom_diagonal`: a quasi-compact
  quasi-separated scheme with the resolution property has affine diagonal.
* `AlgebraicGeometry.Scheme.HasResolutionProperty.of_isAmple`: a scheme with an ample line bundle,
  for instance a projective scheme over a ring, has the resolution property. In particular so does a
  quasi-affine scheme (`AlgebraicGeometry.Scheme.HasResolutionProperty.of_isQuasiAffine`), for
  instance an affine or an empty one.

## References

* [The Stacks Project, Tag 0F85](https://stacks.math.columbia.edu/tag/0F85), the resolution
  property, and [Tag 0F8C](https://stacks.math.columbia.edu/tag/0F8C), the affine diagonal. The
  proof given here does not reduce to Noetherian schemes.
* B. Totaro, *The resolution property for schemes and stacks*, J. reine angew. Math. 577 (2004),
  1–22, Proposition 1.3.
-/

public section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme

open Scheme.Modules

/-- A scheme `X` has the **resolution property** if every finitely presented `𝒪_X`-module is a
quotient of a finite locally free one. -/
class HasResolutionProperty (X : Scheme.{u}) : Prop where
  /-- Every finitely presented module is a quotient of a finite locally free one. -/
  exists_epi_of_isFinitePresentation (M : X.Modules) [M.IsFinitePresentation] :
    ∃ (E : X.Modules) (p : E ⟶ M), isFiniteLocallyFree X E ∧ Epi p

namespace HasResolutionProperty

/-- A scheme with an ample line bundle `L` has the resolution property: a finitely presented module
is a quotient of a finite direct sum of copies of a negative power of `L`. -/
theorem of_isAmple {X : Scheme.{u}} {L : InvertibleSheaf X} (hL : (LineBundleClass.mk L).IsAmple) :
    X.HasResolutionProperty where
  exists_epi_of_isFinitePresentation M _ := by
    have : M.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation M
    obtain ⟨n, m, p, hp⟩ :=
      (M.eventually_exists_epi_biproduct_tensorPow_dual_of_isAmple L hL).exists
    exact ⟨_, p, (isFiniteLocallyFree X).prop_of_isLimit (biproduct.isLimit _) fun _ ↦
      isInvertible_le_isFiniteLocallyFree X _ (TauCeti.tensorPow L n).dual.property, hp⟩

/-- A quasi-affine scheme, for instance an affine one, has the resolution property. -/
instance of_isQuasiAffine (X : Scheme.{u}) [X.IsQuasiAffine] : X.HasResolutionProperty :=
  of_isAmple (L := InvertibleSheaf.trivial X) (by
    rw [LineBundleClass.mk_trivial]
    exact LineBundleClass.isAmple_one)

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] [X.HasResolutionProperty]

/-- On a quasi-compact quasi-separated scheme with the resolution property, let `p : G ⟶ M` be an
epimorphism of quasi-coherent sheaves with `M` of finite type. Then some morphism `q : E ⟶ G` from a
finite locally free sheaf has `q ≫ p` an epimorphism. -/
theorem exists_epi_comp {G M : X.Modules} [G.IsQuasicoherent] [M.IsQuasicoherent] [M.IsFiniteType]
    (p : G ⟶ M) [Epi p] :
    ∃ (E : X.Modules) (q : E ⟶ G), isFiniteLocallyFree X E ∧ Epi (q ≫ p) := by
  obtain ⟨P, _, r, _⟩ := exists_isFinitePresentation_epi_comp p
  obtain ⟨E, q, hE, _⟩ := exists_epi_of_isFinitePresentation P
  exact ⟨E, q ≫ r, hE, by rw [Category.assoc]; exact epi_comp q (r ≫ p)⟩

/-- On a quasi-compact quasi-separated scheme with the resolution property, every quasi-coherent
sheaf of finite type is a quotient of a finite locally free one. -/
theorem exists_epi (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ∃ (E : X.Modules) (p : E ⟶ M), isFiniteLocallyFree X E ∧ Epi p := by
  simpa using exists_epi_comp (𝟙 M)

omit [CompactSpace X] [QuasiSeparatedSpace X] [X.HasResolutionProperty] in
/-- Let `I` be an ideal sheaf with support the complement of `V`, let `φ : E ⟶ I` be a morphism from
a finite locally free sheaf, and suppose that `φ s = 1` for some section `s` of `E` over `V`. Then
`U ⊓ V` is affine for every affine open `U`: it is covered by the nonvanishing loci of the functions
`φ e`, for `e` a section of `E` over `U`, and these functions generate the unit ideal on `U ⊓ V`. -/
private theorem isAffineOpen_inf_of_app_eq_one {I : X.IdealSheafData} {U V : X.Opens}
    (hU : IsAffineOpen U) (hI : I.support.compl = V) {E : X.Modules} [E.IsLocallyFree]
    [E.IsFiniteType] (φ : E ⟶ I.sheaf) (s : Γ(E, V))
    (hs : (φ ≫ I.sheafι).app V s = (1 : Γ(X, V))) : IsAffineOpen (U ⊓ V) := by
  -- The sections of `𝒪_X` as a module are the functions; `a W e` is the function `φ e`.
  let a (W : X.Opens) : Γ(E, W) →ₗ[Γ(X, W)] Γ(X, W) :=
    { toFun e := (φ ≫ I.sheafι).app W e
      map_add' := map_add ((φ ≫ I.sheafι).app W).hom
      map_smul' := (φ ≫ I.sheafι).app_smul }
  have ha {W W' : X.Opens} (h : W' ≤ W) (e : Γ(E, W)) :
      a W' (E.presheaf.map (homOfLE h).op e) = X.presheaf.map (homOfLE h).op (a W e) :=
    (φ ≫ I.sheafι).naturality_apply (homOfLE h) e
  have has : a V s = 1 := hs
  have hle (e : Γ(E, U)) : X.basicOpen (a U e) ≤ U ⊓ V :=
    le_inf (X.basicOpen_le _) ((I.basicOpen_le_support_compl (U := ⟨U, hU⟩) (by
      rw [← I.sections_eq_ideal]
      exact I.sheafι_app_mem U _)).trans hI.le)
  refine isAffineOpen_of_isAffineOpen_basicOpen _
    (Set.range fun e ↦ X.presheaf.map (homOfLE inf_le_left).op (a U e)) ?_ ?_
  · -- `φ` maps `E(U ⊓ V)` into the ideal, since the restrictions from `U` span `E(U ⊓ V)`.
    have hmem (x : Γ(E, U ⊓ V)) : a (U ⊓ V) x ∈ Ideal.span
        (Set.range fun e ↦ X.presheaf.map (homOfLE inf_le_left).op (a U e)) := by
      have hx := Submodule.mem_map_of_mem (f := a (U ⊓ V))
        ((E.span_range_presheaf_map_eq_top hU inf_le_left).ge (Submodule.mem_top (x := x)))
      rw [Submodule.map_span, ← Set.range_comp] at hx
      simpa only [Function.comp_def, ha] using hx
    rw [Ideal.eq_top_iff_one]
    simpa only [ha, has, map_one] using hmem (E.presheaf.map (homOfLE inf_le_right).op s)
  · rintro _ ⟨e, rfl⟩
    rw [Scheme.basicOpen_res, inf_eq_right.2 (hle e)]
    exact hU.basicOpen _

/-- On a quasi-compact quasi-separated scheme with the resolution property, the intersection of two
affine opens is affine. This is superseded by `IsAffineOpen.inf` once `isAffineHom_diagonal` is
available. -/
private theorem isAffineOpen_inf {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsAffineOpen (U ⊓ V) := by
  -- `I` is the ideal of functions vanishing outside `V`, and `1` is a section of `I` over `V`.
  let I := IdealSheafData.vanishingIdeal V.compl
  have hI : I.support.compl = V := IdealSheafData.support_compl_vanishingIdeal_compl V
  obtain ⟨t, ht⟩ : ∃ t : Γ(I.sheaf, V), I.sheafι.app V t = (1 : Γ(X, V)) :=
    ⟨_, I.sheafι_app_sectionMk 1 ((I.one_mem_sections_iff_le_support_compl V).2 hI.ge)⟩
  -- A morphism from a finite locally free sheaf to `I` reaches this section.
  obtain ⟨G, _, ψ, hψ⟩ := exists_isFinitePresentation_forall_exists_app_eq I.sheaf
    (fun _ : Unit ↦ V) (fun _ ↦ hV.isCompact) fun _ ↦ t
  obtain ⟨w, rfl⟩ : ∃ w : Γ(G, V), ψ.app V w = t := hψ ()
  have : G.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation G
  obtain ⟨E, p, hE, _⟩ := exists_epi_of_isFinitePresentation G
  have := E.isQuasicoherent_of_isFiniteLocallyFree hE
  obtain ⟨_, _⟩ := E.isFiniteLocallyFree_iff_isLocallyFree_and_isFiniteType.1 hE
  obtain ⟨s, rfl⟩ := p.app_surjective_of_epi_of_isAffineOpen V hV w
  exact isAffineOpen_inf_of_app_eq_one hU hI (p ≫ ψ) s ht

/-- **The resolution property forces an affine diagonal.** A quasi-compact quasi-separated scheme
with the resolution property has affine diagonal. -/
instance isAffineHom_diagonal : IsAffineHom (pullback.diagonal (terminal.from X)) :=
  isAffineHom_diagonal_iff.2 fun _ _ _ _ _ _ hU hV ↦ isAffineOpen_inf hU hV

end HasResolutionProperty

/-- On a quasi-compact quasi-separated scheme, the resolution property holds if and only if every
quasi-coherent sheaf of finite type is a quotient of a finite locally free one. -/
theorem hasResolutionProperty_iff_forall_isFiniteType (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] :
    X.HasResolutionProperty ↔ ∀ (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType],
      ∃ (E : X.Modules) (p : E ⟶ M), isFiniteLocallyFree X E ∧ Epi p :=
  ⟨fun _ M _ _ ↦ HasResolutionProperty.exists_epi M, fun h ↦ ⟨fun M _ ↦
    have : M.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation M
    h M⟩⟩

end AlgebraicGeometry.Scheme
