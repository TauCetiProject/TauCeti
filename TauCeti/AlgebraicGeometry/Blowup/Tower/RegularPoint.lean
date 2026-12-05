/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Tower.Basic
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Pullback
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.Blowup.Regular
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality

/-!
# Towers of blowups at regular points of surfaces

A tower of blowups is a *regular point tower* when each centre is a closed point, with its reduced
structure, at which the current scheme is regular of dimension two. Every closed point of a smooth
surface over a field is such a point, and blowing one up gives a smooth surface again, so the towers
of closed point blowups through which birational maps of smooth projective surfaces factor, and
through which a rational surface is compared with the projective plane, are regular point towers.

A single such blowup `π` satisfies `𝒪 ≅ π_* 𝒪` and `Rⁱπ_* 𝒪 = 0` for `i > 0`. This file
transports the consequences along the whole tower `T.toBase : Y ⟶ X`:

* it induces isomorphisms on functions over every open of `X`
  (`TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower.isIso_app_toBase`);
* pullback along it preserves the cohomology of every finite locally free sheaf, in particular
  that of the structure sheaf (`IsRegularPointTower.nonempty_cohomologyLinearEquiv_pullback`,
  `IsRegularPointTower.nonempty_cohomologyLinearEquiv_trivial`);
* over a field it preserves the Euler characteristics of line bundles and the surface
  intersection pairing (`IsRegularPointTower.eulerCharBelow_pullback_toBase`,
  `IsRegularPointTower.classIntersectionNumber_pullback_toBase`).

The tower also preserves regularity and integrality (`IsRegularPointTower.isRegular`,
`IsRegularPointTower.isIntegral`). On an integral locally Noetherian base its projection is a
modification (`IsRegularPointTower.isModification_toBase`), so it is proper and birational, and the
top of a tower over a rational scheme is rational (`IsRegularPointTower.isRationalOver`).

## Main definitions

* `TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower`: every centre of the tower is a closed
  point at which the current scheme is regular of dimension two.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter V, Proposition 3.2, Proposition 3.4 and
  Theorem 5.5.
* The Stacks Project, [Tag 0AGS](https://stacks.math.columbia.edu/tag/0AGS) and
  [Tag 0C5R](https://stacks.math.columbia.edu/tag/0C5R).
* The predicate on centres, the stagewise transport of cohomology and the modification and
  rationality statements follow
  [QPainleve's closed point towers](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Blowup/Tower/Point.lean),
  [QPainleve's tower cohomology](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Blowup/Tower/Cohomology.lean)
  and
  [QPainleve's tower modifications](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Blowup/Tower/Modification.lean)
  (Apache-2.0), which state them for smooth surfaces over a perfect field.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

namespace BlowupTower

variable {X Y Z : Scheme.{u}} {m n : ℕ}

/-- A tower of blowups at regular points: every centre is the reduced closed point `p` of the
current scheme, and the local ring at `p` is regular of dimension two. -/
inductive IsRegularPointTower (X : Scheme.{u}) :
    {n : ℕ} → {Y : Scheme.{u}} → BlowupTower X n Y → Prop
  /-- The empty tower has no centres. -/
  | nil : IsRegularPointTower X .nil
  /-- Blow up a closed point of the top at which it is regular of dimension two. -/
  | snoc {n : ℕ} {Y : Scheme.{u}} {T : BlowupTower X n Y} (hT : IsRegularPointTower X T) (p : Y)
      (hp : IsClosed ({p} : Set Y)) (hreg : IsRegularLocalRing (Y.presheaf.stalk p))
      (hdim : ringKrullDim (Y.presheaf.stalk p) = 2) :
      IsRegularPointTower X (T.snoc (vanishingIdeal ⟨closure {p}, isClosed_closure⟩))

namespace IsRegularPointTower

/-- A nonempty tower is a regular point tower exactly when its first stages are, and its last
centre is the reduced closed point of a point at which the top is regular of dimension two. -/
theorem snoc_iff {T : BlowupTower X n Y} {I : Y.IdealSheafData} :
    IsRegularPointTower X (T.snoc I) ↔
      IsRegularPointTower X T ∧ ∃ p : Y, IsClosed ({p} : Set Y) ∧
        IsRegularLocalRing (Y.presheaf.stalk p) ∧ ringKrullDim (Y.presheaf.stalk p) = 2 ∧
          I = vanishingIdeal ⟨closure {p}, isClosed_closure⟩ := by
  constructor
  · -- Read off the last constructor, keeping the tower general so that `cases` applies.
    have step {d : ℕ} {W : Scheme.{u}} {S : BlowupTower X d W} (hS : IsRegularPointTower X S) :
        match S with
        | .nil => True
        | @BlowupTower.snoc _ _ V U J => IsRegularPointTower X U ∧ ∃ p : V,
            IsClosed ({p} : Set V) ∧ IsRegularLocalRing (V.presheaf.stalk p) ∧
              ringKrullDim (V.presheaf.stalk p) = 2 ∧
                J = vanishingIdeal ⟨closure {p}, isClosed_closure⟩ := by
      cases hS with
      | nil => trivial
      | snoc hU p hp hreg hdim => exact ⟨hU, p, hp, hreg, hdim, rfl⟩
    exact fun h ↦ step h
  · rintro ⟨hT, p, hp, hreg, hdim, rfl⟩
    exact hT.snoc p hp hreg hdim

/-- A concatenation of towers is a regular point tower exactly when both towers are. -/
theorem append_iff {T : BlowupTower X m Y} {U : BlowupTower Y n Z} :
    IsRegularPointTower X (T.append U) ↔ IsRegularPointTower X T ∧ IsRegularPointTower Y U := by
  induction U with
  | nil => simp only [append_nil, IsRegularPointTower.nil, and_true]
  | snoc U I ih => simp only [append_snoc, snoc_iff, ih, and_assoc]

/-- Two consecutive regular point towers form a regular point tower. -/
protected theorem append {T : BlowupTower X m Y} {U : BlowupTower Y n Z}
    (hT : IsRegularPointTower X T) (hU : IsRegularPointTower Y U) :
    IsRegularPointTower X (T.append U) :=
  append_iff.mpr ⟨hT, hU⟩

/-- **A regular point tower preserves regularity.** -/
theorem isRegular [IsRegular X] {T : BlowupTower X n Y} (hT : IsRegularPointTower X T) :
    IsRegular Y := by
  induction hT with
  | nil => infer_instance
  | snoc _ p hp _ hdim ih =>
    have := ih
    exact Scheme.IdealSheafData.isRegular_blowup_vanishingIdeal_closure_singleton hp hdim

/-- A closed point whose local ring has dimension two is not the whole scheme. -/
private theorem support_vanishingIdeal_ne_top {p : Y} (hp : IsClosed ({p} : Set Y))
    (hdim : ringKrullDim (Y.presheaf.stalk p) = 2) :
    (vanishingIdeal ⟨closure {p}, isClosed_closure⟩).support ≠ ⊤ := by
  intro h
  -- Otherwise `p` would be the only point, so it would have no proper generization.
  have hall (q : Y) : q = p := by
    have hq : q ∈ closure ({p} : Set Y) := by
      rw [← Closeds.coe_mk (closure {p}) isClosed_closure,
        ← Scheme.IdealSheafData.coe_support_vanishingIdeal, h]
      trivial
    rwa [hp.closure_eq, Set.mem_singleton_iff] at hq
  have hmax : IsMax p := fun q _ ↦ (hall q).symm ▸ le_rfl
  rw [ringKrullDim_stalk_eq_coheight, Order.coheight_eq_zero.mpr hmax] at hdim
  norm_num at hdim

/-- **A regular point tower of an integral scheme is integral.** -/
theorem isIntegral [IsIntegral X] {T : BlowupTower X n Y} (hT : IsRegularPointTower X T) :
    IsIntegral Y := by
  induction hT with
  | nil => infer_instance
  | snoc _ p hp _ hdim ih =>
    have := ih
    exact Scheme.IdealSheafData.isIntegral_blowup (support_vanishingIdeal_ne_top hp hdim)

/-- **The projection of a regular point tower is a modification.** Over an integral locally
Noetherian base, the projection of a regular point tower is proper and an isomorphism over a dense
open subset; in particular it is birational. -/
theorem isModification_toBase [IsIntegral X] [IsLocallyNoetherian X] {T : BlowupTower X n Y}
    (hT : IsRegularPointTower X T) : IsModification T.toBase := by
  induction hT with
  | nil => simpa only [toBase_nil] using (inferInstance : IsModification (𝟙 X))
  | @snoc n Y T hT p hp _ hdim ih =>
    have := ih
    have := hT.isIntegral
    have := T.isLocallyNoetherian
    have := Scheme.IdealSheafData.isModification_blowupToBase_of_irreducibleSpace
      (support_vanishingIdeal_ne_top hp hdim)
    rw [toBase_snoc]
    infer_instance

/-- **A regular point tower of a rational scheme is rational.** If an integral locally Noetherian
scheme `X` is rational over `S` through `s : X ⟶ S`, then so is the top of every regular point
tower over `X`, through the projection followed by `s`. -/
theorem isRationalOver [IsIntegral X] [IsLocallyNoetherian X] {T : BlowupTower X n Y}
    (hT : IsRegularPointTower X T) {S : Scheme.{u}} (s : X ⟶ S) [Scheme.IsRationalOver s] :
    Scheme.IsRationalOver (T.toBase ≫ s) := by
  have := hT.isModification_toBase
  obtain ⟨e, he⟩ := IsModification.birationalOver T.toBase
  exact Scheme.BirationalOver.isRationalOver (T.toBase ≫ s) s
    ⟨e, by simpa only [Category.comp_id, Category.assoc] using congrArg (· ≫ s) he⟩

/-- **A regular point tower preserves functions.** Over a locally Noetherian base, the projection
of a regular point tower induces an isomorphism on functions over every open, that is
`𝒪_X ≅ (T.toBase)_* 𝒪_Y`. -/
theorem isIso_app_toBase [IsLocallyNoetherian X] {T : BlowupTower X n Y}
    (hT : IsRegularPointTower X T) (U : X.Opens) : IsIso (T.toBase.app U) := by
  induction hT with
  | nil =>
    have : IsIso (BlowupTower.nil (X := X)).toBase := by rw [toBase_nil]; infer_instance
    infer_instance
  | @snoc n Y T _ p hp _ hdim ih =>
    have := ih
    have := T.isLocallyNoetherian
    have := Scheme.IdealSheafData.isIso_app_blowupToBase_vanishingIdeal_closure_singleton hp hdim
      (T.toBase ⁻¹ᵁ U)
    rw [toBase_snoc, Scheme.Hom.comp_app]
    exact IsIso.comp_isIso' ih this

/-- **A regular point tower preserves the cohomology of vector bundles.** Let `T` be a regular point
tower over a locally Noetherian scheme `X` over a commutative ring `R`, with top `Y` over `R`
through the projection. For every finite locally free sheaf `E` on `X`, pullback along the
projection gives `Hⁱ(X, E) ≃ Hⁱ(Y, T.toBase^* E)` over `R`. -/
theorem nonempty_cohomologyLinearEquiv_pullback (R : Type u) [CommRing R] [IsLocallyNoetherian X]
    [hX : X.Over (Spec (.of R))] {T : BlowupTower X n Y} (hT : IsRegularPointTower X T)
    [Y.Over (Spec (.of R))] [T.toBase.IsOver (Spec (.of R))] (E : FiniteLocallyFreeSheaf X)
    (i : ℕ) :
    Nonempty (Cohomology E.obj i ≃ₗ[R]
      Cohomology ((FiniteLocallyFreeSheaf.pullback T.toBase).obj E).obj i) := by
  -- The structure morphism of the top changes along the induction, so it is generalized.
  revert ‹Y.Over (Spec (.of R))› ‹T.toBase.IsOver (Spec (.of R))›
  induction hT with
  | nil =>
    intro hY h
    rw [toBase_nil] at h ⊢
    -- The identity is affine, so it has no higher direct images. The top and the base are the
    -- same scheme with possibly different structure morphisms, so these are named explicitly.
    exact ⟨@Scheme.Hom.cohomologyPullbackLinearEquivOfIsIsoApp X X (𝟙 X) R _ hY hX h
      (fun _ ↦ inferInstance)
      (fun q ↦ Scheme.Hom.isZero_higherDirectImage_succ_of_isAffineHom (𝟙 X) _ q) E i⟩
  | @snoc n Y T _ p hp _ hdim ih =>
    intro _ h
    have := T.isLocallyNoetherian
    -- View the previous top over `R` through its projection, and compare stage by stage.
    let : Y.Over (Spec (.of R)) := ⟨T.toBase ≫ X ↘ Spec (.of R)⟩
    have : T.toBase.IsOver (Spec (.of R)) := ⟨rfl⟩
    set π := (vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowupToBase
    have : π.IsOver (Spec (.of R)) := ⟨by
      rw [show Y ↘ Spec (.of R) = T.toBase ≫ X ↘ Spec (.of R) from rfl, ← Category.assoc,
        ← toBase_snoc]
      exact comp_over _ _⟩
    obtain ⟨e₁⟩ := ih
    let e₂ := π.cohomologyPullbackLinearEquivOfIsIsoApp R
      (Scheme.IdealSheafData.isIso_app_blowupToBase_vanishingIdeal_closure_singleton hp hdim)
      (Scheme.IdealSheafData.isZero_higherDirectImage_blowupToBase_vanishingIdeal_closure_singleton
        hp hdim) ((FiniteLocallyFreeSheaf.pullback T.toBase).obj E) i
    let e₃ := Scheme.Modules.cohomologyBaseLinearEquivOfIso R
      ((ObjectProperty.ι _).mapIso ((FiniteLocallyFreeSheaf.pullbackComp π T.toBase).app E)) i
    rw [toBase_snoc]
    exact ⟨e₁.trans (e₂.trans e₃)⟩

/-- **A regular point tower preserves the cohomology of the structure sheaf.** Over a locally
Noetherian base `X` over a commutative ring `R`, `Hⁱ(X, 𝒪_X) ≃ Hⁱ(Y, 𝒪_Y)` over `R`. -/
theorem nonempty_cohomologyLinearEquiv_trivial (R : Type u) [CommRing R] [IsLocallyNoetherian X]
    [X.Over (Spec (.of R))] {T : BlowupTower X n Y} (hT : IsRegularPointTower X T)
    [Y.Over (Spec (.of R))] [T.toBase.IsOver (Spec (.of R))] (i : ℕ) :
    Nonempty (Cohomology (InvertibleSheaf.trivial X).obj i ≃ₗ[R]
      Cohomology (InvertibleSheaf.trivial Y).obj i) := by
  obtain ⟨e⟩ := hT.nonempty_cohomologyLinearEquiv_pullback R
    ((InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.trivial X)) i
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at e
  exact ⟨e.trans (Scheme.Modules.cohomologyBaseLinearEquivOfIso R
    (eqToIso (InvertibleSheaf.pullback_obj_obj _ _).symm ≪≫
      (ObjectProperty.ι _).mapIso (InvertibleSheaf.pullbackTrivialIso T.toBase)) i)⟩

section Field

variable (k : Type u) [Field k] [IsLocallyNoetherian X] [X.Over (Spec (.of k))]
  {T : BlowupTower X n Y} [Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))]

/-- **A regular point tower preserves Euler characteristics of line bundles.** Over a field `k`,
pullback along the projection of a regular point tower preserves the truncated Euler
characteristics `Σ_{i<m} (-1)ⁱ dim_k Hⁱ` of line-bundle classes. -/
theorem eulerCharBelow_pullback_toBase (hT : IsRegularPointTower X T) (a : LineBundleClass X)
    (m : ℕ) :
    LineBundleClass.eulerCharBelow k (LineBundleClass.pullback T.toBase a) m =
      LineBundleClass.eulerCharBelow k a m := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  rw [LineBundleClass.pullback_mk, LineBundleClass.eulerCharBelow_mk,
    LineBundleClass.eulerCharBelow_mk, Scheme.Modules.eulerCharBelow_def,
    Scheme.Modules.eulerCharBelow_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨e⟩ := hT.nonempty_cohomologyLinearEquiv_pullback k
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L) i
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at e
  rw [InvertibleSheaf.pullback_obj_obj]
  exact congrArg (fun d : ℕ ↦ (-1 : ℤ) ^ i * (d : ℤ)) e.finrank_eq.symm

/-- **A regular point tower is an isometry for the surface intersection pairing.** Over a field
`k`, pullback along the projection of a regular point tower preserves the intersection pairing
`a · b = χ(𝒪) − χ(a⁻¹) − χ(b⁻¹) + χ(a⁻¹ ⊗ b⁻¹)` of line-bundle classes. -/
theorem classIntersectionNumber_pullback_toBase (hT : IsRegularPointTower X T)
    (a b : LineBundleClass X) :
    Chow.classIntersectionNumber k Y (LineBundleClass.pullback T.toBase a)
        (LineBundleClass.pullback T.toBase b) =
      Chow.classIntersectionNumber k X a b := by
  rw [Chow.classIntersectionNumber_eq, Chow.classIntersectionNumber_eq,
    ← LineBundleClass.pullback_one T.toBase, ← LineBundleClass.pullback_inv,
    ← LineBundleClass.pullback_inv, ← LineBundleClass.pullback_mul]
  simp only [hT.eulerCharBelow_pullback_toBase k]

end Field

end IsRegularPointTower

end BlowupTower

end TauCeti.AlgebraicGeometry
