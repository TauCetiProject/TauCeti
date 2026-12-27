/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Conormal.Immersion
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Modules.Differentials.Cotangent.Sequence
import TauCeti.AlgebraicGeometry.Modules.Differentials.Ramification
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Restriction.Exactness
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact
import TauCeti.RingTheory.Kaehler.Conormal.Tower

/-!
# Conormal sheaves of two immersions related by a smooth morphism

Let `i : X ⟶ Y` and `i' : X ⟶ Y'` be immersions over `Spec R`, with ideals `I` and `I'`, and let
`p : Y' ⟶ Y` be a smooth morphism with `i' ≫ p = i`. This file proves that the sequences

`0 ⟶ I/I² ⟶ I'/I'² ⟶ i'^* Ω_{Y'/Y} ⟶ 0` and `0 ⟶ i^* Ω_{Y/R} ⟶ i'^* Ω_{Y'/R} ⟶ i'^* Ω_{Y'/Y} ⟶ 0`

are short exact. No regularity of the immersions is assumed, and the exactness of
`I/I² ⟶ I'/I'² ⟶ i'^* Ω_{Y'/Y} ⟶ 0` does not need `p` to be smooth. The second sequence is the
pullback of the cotangent sequence of `p`. The first is checked on affine opens, where it is the
statement about conormal modules of `A → P → B` with `A → B` surjective proved in
`TauCeti.RingTheory.Kaehler.Conormal.Tower`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.conormalRelativeDifferential`: the morphism
  `I'/I'² ⟶ i'^* Ω_{Y'/Y}` that sends the class of `f` to the pullback of `df`.
* `AlgebraicGeometry.Scheme.Hom.exact_conormalHom` and
  `AlgebraicGeometry.Scheme.Hom.epi_conormalRelativeDifferential`: the first sequence is right
  exact, for an arbitrary morphism `p`.
* `AlgebraicGeometry.Scheme.Hom.shortExact_conormalHom`: the first sequence is short exact.
* `AlgebraicGeometry.Scheme.Hom.shortExact_pullbackCotangentMap`: the second sequence is short
  exact.

## References

* [The Stacks Project, Tag 06AB](https://stacks.math.columbia.edu/tag/06AB)
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Hom

noncomputable section

variable (R : Type u) [CommRing R] {X Y Y' : Scheme.{u}} {i : X ⟶ Y} {i' : X ⟶ Y'} {p : Y' ⟶ Y}
  [Y.Over (Spec (.of R))] [Y'.Over (Spec (.of R))] [p.IsOver (Spec (.of R))]

section Affine

variable {W : Y.Opens} {W' : Y'.Opens} {V : X.Opens}

variable (i' p) in
/-- Over compatible affine opens, the sections of the pullback of `Ω_{Y'/Y}` to `X` are the scalar
extension of a module of relative Kähler differentials. -/
private theorem exists_equiv_sections_pullback_cokernel (hW : IsAffineOpen W)
    (hW' : IsAffineOpen W') (hV : IsAffineOpen V) (hWW' : W' ≤ p ⁻¹ᵁ W) (hVW' : V ≤ i' ⁻¹ᵁ W') :
    letI : Algebra Γ(Y, W) Γ(Y', W') := (p.appLE W W' hWW').hom.toAlgebra
    letI : Algebra Γ(Y', W') Γ(X, V) := (i'.appLE W' V hVW').hom.toAlgebra
    ∃ e : Γ(X, V) ⊗[Γ(Y', W')] Ω[Γ(Y', W')⁄Γ(Y, W)] ≃+
        Γ((Scheme.Modules.pullback i').obj (cokernel (cotangentMap R p)), V),
      ∀ x : Γ(Y', W'), e (1 ⊗ₜ KaehlerDifferential.D Γ(Y, W) Γ(Y', W') x) =
        i'.pullbackSectionsLE (cokernel (cotangentMap R p)) W' V hVW'
          ((cokernel.π (cotangentMap R p)).app W'
            ((Y'.universalDerivation R).d (X := op W') x)) := by
  let : Algebra Γ(Y, W) Γ(Y', W') := (p.appLE W W' hWW').hom.toAlgebra
  let : Algebra Γ(Y', W') Γ(X, V) := (i'.appLE W' V hVW').hom.toAlgebra
  let M := cokernel (cotangentMap R p)
  let := Module.compHom Γ((Scheme.Modules.pullback i').obj M, V) (i'.appLE W' V hVW').hom
  let := IsScalarTower.of_compHom Γ(Y', W') Γ(X, V) Γ((Scheme.Modules.pullback i').obj M, V)
  have hb := i'.isBaseChange_pullbackSectionsLE_appLE M hW' hV hVW'
  let e₁ := cotangentCokernelSectionsEquiv R p ⟨W, hW⟩ ⟨W', hW'⟩ hWW'
  refine ⟨((TensorProduct.congr (.refl _ _) e₁).trans
    (hb.equiv.restrictScalars Γ(Y', W'))).toAddEquiv, fun x ↦ ?_⟩
  have h := cotangentCokernelSectionsEquiv_D R p ⟨W, hW⟩ ⟨W', hW'⟩ hWW' x
  refine (hb.equiv_tmul _ _).trans ((one_smul _ _).trans ?_)
  rw [LinearMap.coe_toLinearMapOfCompHom]
  exact congrArg _ h

private theorem conormalMk_surjective_of_eq [IsImmersion i] (hW : IsAffineOpen W)
    (hWc : W ≤ i.coborderRange) (hV : V = i ⁻¹ᵁ W) :
    Function.Surjective (i.conormalMk W V hV.le) := by
  subst hV
  exact i.conormalMk_surjective hW hWc

private theorem conormalMk_eq_zero_iff_of_eq [IsImmersion i] (hW : IsAffineOpen W)
    (hWc : W ≤ i.coborderRange) (hV : V = i ⁻¹ᵁ W) (f : RingHom.ker (i.app W).hom) :
    i.conormalMk W V hV.le f = 0 ↔ f.val ∈ RingHom.ker (i.app W).hom ^ 2 := by
  subst hV
  exact i.conormalMk_eq_zero_iff hW hWc f

private theorem appLE_surjective_of_eq [IsImmersion i] (hW : IsAffineOpen W)
    (hWc : W ≤ i.coborderRange) (hV : V = i ⁻¹ᵁ W) :
    Function.Surjective (i.appLE W V hV.le) := by
  refine (i.appLE_congr hV.le rfl hV (fun f ↦ Function.Surjective f)).mpr ?_
  rw [Scheme.Hom.appLE_eq_app]
  exact i.app_surjective_of_le_coborderRange hW hWc

/-- `conormalHom` on the class of `a`, in terms of the restriction of `p^♯ a` to a smaller open. -/
private theorem conormalHom_app_conormalMk_appLE [IsImmersion i] [IsImmersion i'] (h : i' ≫ p = i)
    (hWW' : W' ≤ p ⁻¹ᵁ W) (hV : V ≤ i ⁻¹ᵁ W) (hV' : V ≤ i' ⁻¹ᵁ W')
    (a : RingHom.ker (i.app W).hom) (ha : p.appLE W W' hWW' a ∈ RingHom.ker (i'.app W').hom) :
    (conormalHom h).app V (i.conormalMk W V hV a) =
      i'.conormalMk W' V hV' ⟨p.appLE W W' hWW' a, ha⟩ :=
  (conormalHom_app_conormalMk h W V hV a).trans
    (i'.conormalMk_map (homOfLE hWW') hV' ⟨_, app_mem_ker_app_of_comp_eq h a.property⟩).symm

end Affine

variable [IsImmersion i] [IsImmersion i']

variable (i' p) in
/-- For an immersion `i' : X ⟶ Y'` and a morphism `p : Y' ⟶ Y`, the morphism from the conormal sheaf
of `i'` to the pullback of `Ω_{Y'/Y}` that sends the class of a function `f` to the pullback of
`df`. -/
def conormalRelativeDifferential :
    i'.conormalModule ⟶ (Scheme.Modules.pullback i').obj (cokernel (cotangentMap R p)) :=
  i'.conormalMap R ≫ (Scheme.Modules.pullback i').map (cokernel.π _)

omit [IsImmersion i] in
/-- `conormalRelativeDifferential` is the conormal map followed by the projection
`Ω_{Y'/R} ⟶ Ω_{Y'/Y}`. -/
@[reassoc (attr := simp)]
theorem conormalMap_comp_map_cokernel_π :
    i'.conormalMap R ≫ (Scheme.Modules.pullback i').map (cokernel.π (cotangentMap R p)) =
      conormalRelativeDifferential R i' p :=
  (rfl)

/-- `conormalRelativeDifferential` sends the class of `f` to the pullback of `df`. -/
@[simp]
theorem conormalRelativeDifferential_app_conormalMk (W : Y'.Opens) (V : X.Opens)
    (hV : V ≤ i' ⁻¹ᵁ W) (f : RingHom.ker (i'.app W).hom) :
    (conormalRelativeDifferential R i' p).app V (i'.conormalMk W V hV f) =
      i'.pullbackSectionsLE (cokernel (cotangentMap R p)) W V hV
        ((cokernel.π (cotangentMap R p)).app W
          ((Y'.universalDerivation R).d (X := op W) f.val)) := by
  rw [conormalRelativeDifferential, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    conormalMap_app_conormalMk]
  exact i'.pullbackSectionsLE_naturality _ W V hV (cokernel.π (cotangentMap R p)) _

omit [IsImmersion i] [IsImmersion i'] in
/-- The pulled-back cotangent map of `p` is killed by the projection onto the pullback of
`Ω_{Y'/Y}`. -/
@[reassoc (attr := simp)]
theorem pullbackCotangentMap_comp_map_cokernel_π (h : i' ≫ p = i) :
    pullbackCotangentMap R p h ≫
      (Scheme.Modules.pullback i').map (cokernel.π (cotangentMap R p)) = 0 := by
  rw [pullbackCotangentMap_def, Category.assoc, Category.assoc, ← Functor.map_comp,
    cokernel.condition, Functor.map_zero, comp_zero, comp_zero]

/-- The composite `I/I² ⟶ I'/I'² ⟶ i'^* Ω_{Y'/Y}` vanishes: a function pulled back from `Y` has zero
differential relative to `Y`. -/
@[reassoc (attr := simp)]
theorem conormalHom_comp_conormalRelativeDifferential (h : i' ≫ p = i) :
    conormalHom h ≫ conormalRelativeDifferential R i' p = 0 := by
  rw [conormalRelativeDifferential, conormalHom_comp_conormalMap_assoc,
    pullbackCotangentMap_comp_map_cokernel_π, comp_zero]

private theorem exists_affine_nhds (h : i' ≫ p = i) (x : X) (U : X.Opens) (hx : x ∈ U) :
    ∃ (W : Y.Opens) (W' : Y'.Opens), IsAffineOpen W ∧ IsAffineOpen W' ∧ W' ≤ p ⁻¹ᵁ W ∧
      W ≤ i.coborderRange ∧ W' ≤ i'.coborderRange ∧ i ⁻¹ᵁ W = i' ⁻¹ᵁ W' ∧ x ∈ i ⁻¹ᵁ W ∧
      i ⁻¹ᵁ W ≤ U := by
  have hrange {Z : Scheme.{u}} (j : X ⟶ Z) [IsImmersion j] : j x ∈ j.coborderRange :=
    subset_coborder ⟨x, rfl⟩
  have hopen {Z : Scheme.{u}} (j : X ⟶ Z) [IsImmersion j] (O : X.Opens) (hO : x ∈ O) :
      ∃ O' : Z.Opens, j x ∈ O' ∧ j ⁻¹ᵁ O' ≤ O := by
    obtain ⟨s, hs, hs'⟩ := j.isEmbedding.isInducing.isOpen_iff.mp O.isOpen
    refine ⟨⟨s, hs⟩, ?_, fun y hy ↦ ?_⟩
    · rwa [← SetLike.mem_coe, Opens.coe_mk, ← Set.mem_preimage, hs']
    · rw [Scheme.Hom.mem_preimage, ← SetLike.mem_coe, Opens.coe_mk, ← Set.mem_preimage, hs'] at hy
      exact hy
  obtain ⟨O, hxO, hOU⟩ := hopen i U hx
  obtain ⟨W₀, hW₀, hxW₀, hW₀le⟩ := exists_isAffineOpen_mem_and_subset
    (show i x ∈ O ⊓ i.coborderRange from ⟨hxO, hrange i⟩)
  have hpx : p (i' x) = i x := by rw [← h, Scheme.Hom.comp_apply]
  obtain ⟨W₁, hW₁, hxW₁, hW₁le⟩ := exists_isAffineOpen_mem_and_subset
    (show i' x ∈ p ⁻¹ᵁ W₀ ⊓ i'.coborderRange from ⟨p.mem_preimage.mpr (hpx.symm ▸ hxW₀), hrange i'⟩)
  obtain ⟨O₁, hxO₁, hO₁⟩ := hopen i (i' ⁻¹ᵁ W₁) hxW₁
  obtain ⟨s, hs, hxs⟩ := hW₀.exists_basicOpen_le ⟨i x, hxO₁⟩ hxW₀
  have hle : W₁ ≤ p ⁻¹ᵁ W₀ := fun y hy ↦ (hW₁le hy).1
  have hsW₀ : Y.basicOpen s ≤ W₀ := Y.basicOpen_le s
  have hW' : W₁ ⊓ p ⁻¹ᵁ (Y.basicOpen s) = Y'.basicOpen (p.appLE W₀ W₁ hle s) := by
    rw [Scheme.Hom.appLE, ConcreteCategory.comp_apply, Scheme.basicOpen_res,
      Scheme.preimage_basicOpen]
  refine ⟨Y.basicOpen s, W₁ ⊓ p ⁻¹ᵁ (Y.basicOpen s), hW₀.basicOpen s, ?_, inf_le_right,
    fun y hy ↦ (hW₀le (hsW₀ hy)).2, fun y hy ↦ (hW₁le hy.1).2, ?_, hxs,
    fun y hy ↦ hOU (hW₀le (hsW₀ hy)).1⟩
  · rw [hW']
    exact hW₁.basicOpen _
  · rw [Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, h]
    exact (inf_eq_right.mpr fun y hy ↦ hO₁ (hs hy)).symm

section Affine

variable {W : Y.Opens} {W' : Y'.Opens} {V : X.Opens}

private theorem conormalHom_app_injective [Smooth p] (h : i' ≫ p = i) (hW : IsAffineOpen W)
    (hW' : IsAffineOpen W') (hWW' : W' ≤ p ⁻¹ᵁ W) (hWc : W ≤ i.coborderRange)
    (hWc' : W' ≤ i'.coborderRange) (hV : V = i ⁻¹ᵁ W) (hV' : V = i' ⁻¹ᵁ W') :
    Function.Injective ((conormalHom h).app V) := by
  let : Algebra Γ(Y, W) Γ(Y', W') := (p.appLE W W' hWW').hom.toAlgebra
  let : Algebra Γ(Y', W') Γ(X, V) := (i'.appLE W' V hV'.le).hom.toAlgebra
  let : Algebra Γ(Y, W) Γ(X, V) := (i.appLE W V hV.le).hom.toAlgebra
  have : IsScalarTower Γ(Y, W) Γ(Y', W') Γ(X, V) := .of_algebraMap_eq fun a ↦
    (appLE_appLE_of_comp_eq h hWW' hV'.le hV.le a).symm
  have : Algebra.Smooth Γ(Y, W) Γ(Y', W') :=
    HasRingHomProperty.appLE @Smooth p ‹_› ⟨W, hW⟩ ⟨W', hW'⟩ hWW'
  have key (x : Γ(i.conormalModule, V)) (hx : (conormalHom h).app V x = 0) : x = 0 := by
    obtain ⟨a, rfl⟩ := conormalMk_surjective_of_eq hW hWc hV x
    have ha : p.appLE W W' hWW' a.val ∈ RingHom.ker (i'.app W').hom := by
      rw [← i'.ker_appLE_of_eq hV']
      exact (appLE_appLE_of_comp_eq h hWW' hV'.le hV.le a.val).trans
        ((i.ker_appLE_of_eq hV).ge a.property)
    rw [conormalHom_app_conormalMk_appLE h hWW' hV.le hV'.le a ha] at hx
    refine (conormalMk_eq_zero_iff_of_eq hW hWc hV a).mpr ?_
    have hx' := (conormalMk_eq_zero_iff_of_eq hW' hWc' hV' _).mp hx
    exact Ideal.pow_right_mono (i.ker_appLE_of_eq hV).le 2
      (KaehlerDifferential.mem_ker_sq_of_algebraMap_mem_ker_sq (P := Γ(Y', W'))
        (appLE_surjective_of_eq hW hWc hV)
        (Ideal.pow_right_mono (i'.ker_appLE_of_eq hV').ge 2 hx'))
  intro x y hxy
  exact sub_eq_zero.mp (key _ (by rw [map_sub, hxy, sub_self]))

private theorem exists_conormalHom_app_eq (h : i' ≫ p = i) (hW : IsAffineOpen W)
    (hW' : IsAffineOpen W') (hWW' : W' ≤ p ⁻¹ᵁ W) (hWc : W ≤ i.coborderRange)
    (hWc' : W' ≤ i'.coborderRange) (hV : V = i ⁻¹ᵁ W) (hV' : V = i' ⁻¹ᵁ W')
    (y : Γ(i'.conormalModule, V)) (hy : (conormalRelativeDifferential R i' p).app V y = 0) :
    ∃ x, (conormalHom h).app V x = y := by
  let : Algebra Γ(Y, W) Γ(Y', W') := (p.appLE W W' hWW').hom.toAlgebra
  let : Algebra Γ(Y', W') Γ(X, V) := (i'.appLE W' V hV'.le).hom.toAlgebra
  let : Algebra Γ(Y, W) Γ(X, V) := (i.appLE W V hV.le).hom.toAlgebra
  have : IsScalarTower Γ(Y, W) Γ(Y', W') Γ(X, V) := .of_algebraMap_eq fun a ↦
    (appLE_appLE_of_comp_eq h hWW' hV'.le hV.le a).symm
  have hVa : IsAffineOpen V := hV ▸ hW.preimage_of_isImmersion i hWc
  obtain ⟨e, he⟩ := exists_equiv_sections_pullback_cokernel R i' p hW hW' hVa hWW' hV'.le
  obtain ⟨b, rfl⟩ := conormalMk_surjective_of_eq hW' hWc' hV' y
  rw [conormalRelativeDifferential_app_conormalMk] at hy
  have hb : b.val ∈ RingHom.ker (algebraMap Γ(Y', W') Γ(X, V)) :=
    (i'.ker_appLE_of_eq hV').ge b.property
  obtain ⟨a, ha, hab⟩ := KaehlerDifferential.exists_mem_ker_sub_algebraMap_mem_ker_sq
    (appLE_surjective_of_eq hW hWc hV) hb (e.injective ((he _).trans (hy.trans (map_zero e).symm)))
  have ha' : a ∈ RingHom.ker (i.app W).hom := (i.ker_appLE_of_eq hV).le ha
  have hpa : p.appLE W W' hWW' a ∈ RingHom.ker (i'.app W').hom := by
    rw [← i'.ker_appLE_of_eq hV']
    exact (appLE_appLE_of_comp_eq h hWW' hV'.le hV.le a).trans ha
  refine ⟨i.conormalMk W V hV.le ⟨a, ha'⟩, ?_⟩
  rw [conormalHom_app_conormalMk_appLE h hWW' hV.le hV'.le _ hpa]
  refine (sub_eq_zero.mp ?_).symm
  rw [← map_sub]
  exact (conormalMk_eq_zero_iff_of_eq hW' hWc' hV' _).mpr
    (Ideal.pow_right_mono (i'.ker_appLE_of_eq hV').le 2 hab)

private theorem conormalRelativeDifferential_app_surjective (h : i' ≫ p = i) (hW : IsAffineOpen W)
    (hW' : IsAffineOpen W') (hWW' : W' ≤ p ⁻¹ᵁ W) (hWc : W ≤ i.coborderRange)
    (hV : V = i ⁻¹ᵁ W) (hV' : V = i' ⁻¹ᵁ W') :
    Function.Surjective ((conormalRelativeDifferential R i' p).app V) := by
  let : Algebra Γ(Y, W) Γ(Y', W') := (p.appLE W W' hWW').hom.toAlgebra
  let : Algebra Γ(Y', W') Γ(X, V) := (i'.appLE W' V hV'.le).hom.toAlgebra
  let : Algebra Γ(Y, W) Γ(X, V) := (i.appLE W V hV.le).hom.toAlgebra
  have : IsScalarTower Γ(Y, W) Γ(Y', W') Γ(X, V) := .of_algebraMap_eq fun a ↦
    (appLE_appLE_of_comp_eq h hWW' hV'.le hV.le a).symm
  have hVa : IsAffineOpen V := hV ▸ hW.preimage_of_isImmersion i hWc
  obtain ⟨e, he⟩ := exists_equiv_sections_pullback_cokernel R i' p hW hW' hVa hWW' hV'.le
  intro z
  obtain ⟨y, rfl⟩ := e.surjective z
  obtain ⟨b, hb, rfl⟩ := KaehlerDifferential.exists_mem_ker_one_tmul_D_eq
    (appLE_surjective_of_eq hW hWc hV) y
  exact ⟨i'.conormalMk W' V hV'.le ⟨b, (i'.ker_appLE_of_eq hV').le hb⟩,
    (conormalRelativeDifferential_app_conormalMk R W' V hV'.le _).trans (he b).symm⟩

end Affine

/-- The preimages in `X` of the affine opens of `Y` and `Y'` over which the conormal sequence is
computed. -/
private def towerBasis (i : X ⟶ Y) [IsImmersion i] (i' : X ⟶ Y') [IsImmersion i'] (p : Y' ⟶ Y) :
    Set X.Opens :=
  {V | ∃ (W : Y.Opens) (W' : Y'.Opens), IsAffineOpen W ∧ IsAffineOpen W' ∧ W' ≤ p ⁻¹ᵁ W ∧
    W ≤ i.coborderRange ∧ W' ≤ i'.coborderRange ∧ V = i ⁻¹ᵁ W ∧ V = i' ⁻¹ᵁ W'}

omit [Y.Over (Spec (.of R))] [Y'.Over (Spec (.of R))] [p.IsOver (Spec (.of R))] in
private theorem isBasis_towerBasis (h : i' ≫ p = i) : Opens.IsBasis (towerBasis i i' p) := by
  refine Opens.isBasis_iff_nbhd.mpr fun {U x} hx ↦ ?_
  obtain ⟨W, W', hW, hW', h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_affine_nhds h x U hx
  exact ⟨_, ⟨W, W', hW, hW', h₁, h₂, h₃, rfl, h₄⟩, h₅, h₆⟩

/-- Let `i : X ⟶ Y` and `i' : X ⟶ Y'` be immersions and let `p : Y' ⟶ Y` be a morphism with
`i' ≫ p = i`, over `Spec R`. The sequence `I/I² ⟶ I'/I'² ⟶ i'^* Ω_{Y'/Y}` is exact. -/
theorem exact_conormalHom (h : i' ≫ p = i) :
    (ShortComplex.mk (conormalHom h) (conormalRelativeDifferential R i' p)
      (conormalHom_comp_conormalRelativeDifferential R h)).Exact := by
  refine ShortComplex.exact_of_isBasis_sectionsFunctor _ (isBasis_towerBasis h) ?_
  rintro V ⟨W, W', hW, hW', hWW', hWc, hWc', hV, hV'⟩
  exact (ShortComplex.moduleCat_exact_iff _).mpr
    (exists_conormalHom_app_eq R h hW hW' hWW' hWc hWc' hV hV')

/-- Let `i : X ⟶ Y` and `i' : X ⟶ Y'` be immersions and let `p : Y' ⟶ Y` be a morphism with
`i' ≫ p = i`, over `Spec R`. The morphism `I'/I'² ⟶ i'^* Ω_{Y'/Y}` is an epimorphism. -/
theorem epi_conormalRelativeDifferential (h : i' ≫ p = i) :
    Epi (conormalRelativeDifferential R i' p) := by
  refine Scheme.Modules.Hom.epi_of_surjective_app_of_isBasis _
    (B := fun V : towerBasis i i' p ↦ V.val)
    (by rw [Subtype.range_val]; exact isBasis_towerBasis h) ?_
  rintro ⟨V, W, W', hW, hW', hWW', hWc, -, hV, hV'⟩
  exact conormalRelativeDifferential_app_surjective R h hW hW' hWW' hWc hV hV'

/-- **The conormal sequence of a smooth tower.** Let `i : X ⟶ Y` and `i' : X ⟶ Y'` be immersions
and let `p : Y' ⟶ Y` be a smooth morphism with `i' ≫ p = i`, over `Spec R`. The conormal sheaves of
`i` and `i'` are related by the short exact sequence `0 ⟶ I/I² ⟶ I'/I'² ⟶ i'^* Ω_{Y'/Y} ⟶ 0`.
Smoothness of `p` is only used for the injectivity of the first map: see `exact_conormalHom` and
`epi_conormalRelativeDifferential` for the rest. -/
theorem shortExact_conormalHom [Smooth p] (h : i' ≫ p = i) :
    (ShortComplex.mk (conormalHom h) (conormalRelativeDifferential R i' p)
      (conormalHom_comp_conormalRelativeDifferential R h)).ShortExact := by
  refine .mk' (exact_conormalHom R h) ?_ (epi_conormalRelativeDifferential R h)
  refine Scheme.Modules.Hom.mono_of_injective_app_of_isBasis _ (isBasis_towerBasis h) ?_
  rintro V ⟨W, W', hW, hW', hWW', hWc, hWc', hV, hV'⟩
  exact conormalHom_app_injective h hW hW' hWW' hWc hWc' hV hV'

omit [IsImmersion i] [IsImmersion i'] in
/-- For a smooth morphism `p : Y' ⟶ Y` over `Spec R` and morphisms `i : X ⟶ Y`, `i' : X ⟶ Y'` with
`i' ≫ p = i`, the pullback to `X` of the cotangent sequence of `p` is a short exact sequence
`0 ⟶ i^* Ω_{Y/R} ⟶ i'^* Ω_{Y'/R} ⟶ i'^* Ω_{Y'/Y} ⟶ 0`. -/
theorem shortExact_pullbackCotangentMap [Smooth p] (h : i' ≫ p = i) :
    (ShortComplex.mk (pullbackCotangentMap R p h)
      ((Scheme.Modules.pullback i').map (cokernel.π (cotangentMap R p)))
      (pullbackCotangentMap_comp_map_cokernel_π R h)).ShortExact := by
  have hS := Scheme.Modules.shortExact_map_pullback_of_isFiniteLocallyFree_X₃ i'
    (shortExact_cotangentMap R p) (isFiniteLocallyFree_cokernel_cotangentMap R p)
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    ((Scheme.Modules.pullbackComp i' p).app (Y.relativeDifferentials R) ≪≫
      (Scheme.Modules.pullbackCongr h).app (Y.relativeDifferentials R))
    (Iso.refl ((Scheme.Modules.pullback i').obj (Y'.relativeDifferentials R)))
    (Iso.refl ((Scheme.Modules.pullback i').obj (cokernel (cotangentMap R p)))) ?_ ?_) hS
  · simp [pullbackCotangentMap_def]
  · simp

end

end AlgebraicGeometry.Scheme.Hom
