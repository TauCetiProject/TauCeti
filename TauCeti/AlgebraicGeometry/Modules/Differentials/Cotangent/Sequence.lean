/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Ramification
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.ShortExact.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.ShortExact.LocallyConstantRank
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.RingTheory.Kaehler.BaseChange

/-!
# The cotangent sequence of a smooth morphism and its determinant

Let `f : X ⟶ Y` be a morphism of schemes over `Spec R`. Its cotangent map
`cotangentMap R f : f^* Ω_{Y/R} ⟶ Ω_{X/R}` has cokernel `Ω_{X/Y}`, the sheaf of relative
differentials of `f`, whose sections over compatible affine opens `U ⊆ f⁻¹ V` are the relative
Kähler differentials `Ω[Γ(X, U)⁄Γ(Y, V)]` (`cotangentCokernelSectionsEquiv`). When `f` is smooth,
the *cotangent sequence*

`0 ⟶ f^* Ω_{Y/R} ⟶ Ω_{X/R} ⟶ Ω_{X/Y} ⟶ 0`

is short exact and `Ω_{X/Y}` is finite locally free (Stacks, Section 29.34). Injectivity
on the left is affine-local: over compatible affine opens the cotangent map is the base-change map
`Γ(X, U) ⊗[Γ(Y, V)] Ω[Γ(Y, V)⁄R] ⟶ Ω[Γ(X, U)⁄R]` of the Jacobi–Zariski sequence, whose kernel is
the image of the first cotangent homology `H¹(L_{Γ(X, U)/Γ(Y, V)})`, and that homology vanishes for
a smooth algebra (`Algebra.H1Cotangent.exact_δ_mapBaseChange`).

Taking determinants of the cotangent sequence gives the canonical line comparison of a smooth
morphism. If `Y` and `X` are smooth over `Spec R` of relative dimensions `n` and `n + r`, the
rank of `Ω_{X/Y}` is `r`, and the determinant of an extension
(`FiniteLocallyFreeSheaf.determinantShortExactIso`) gives

`f^* (det Ω_{Y/R}) ⊗ det Ω_{X/Y} ≅ det Ω_{X/R}`,

with the base factor first: after the pullback comparison for determinants, the determinant of an
extension wedges the pulled-back base forms in front of lifts of the relative forms
(`FiniteLocallyFreeSheaf.exteriorPowerShortExactIso_hom_app`). This is the comparison through
which a canonical section of `X` restricts to a smooth fiber of `f`, tensored with the fiber of the
base canonical line.

## Main declarations

* `TauCeti.AlgebraicGeometry.mono_cotangentMap_of_smooth`: for smooth `f`, the cotangent map is a
  monomorphism;
* `TauCeti.AlgebraicGeometry.shortExact_cotangentMap`: the cotangent sequence is short exact
  whenever the cotangent map is a monomorphism, in particular for a smooth morphism;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.cotangentCokernel`: the relative differentials
  `Ω_{X/Y}` of a smooth morphism, as a finite locally free sheaf, with
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply_eq_add`
  computing the rank of `Ω_{X/R}` as that of `Ω_{Y/R}` plus that of `Ω_{X/Y}`;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.cotangentCokernel`: the same sheaf as
  a finite locally free sheaf of constant rank `r`;
* `TauCeti.AlgebraicGeometry.determinantCotangentIso`: the canonical line comparison
  `f^* (det Ω_{Y/R}) ⊗ det Ω_{X/Y} ≅ det Ω_{X/R}`, and
  `TauCeti.AlgebraicGeometry.LineBundleClass.mk_determinant_relativeDifferentials`, its
  consequence in the Picard group;
* `TauCeti.AlgebraicGeometry.detCotangentIso`: the same comparison in locally constant rank,
  between the determinants `FiniteLocallyFreeSheaf.det` that define the canonical line;
* `AlgebraicGeometry.Scheme.Hom.shortExact_pullbackCotangentMap`: the pullback of the cotangent
  sequence along any morphism is short exact;
* `TauCeti.AlgebraicGeometry.isVectorBundleOfRank_cokernel_cotangentMap`: `Ω_{X/Y}` has rank `r`
  when `f` is smooth of relative dimension `r`, and
  `AlgebraicGeometry.Scheme.Hom.isVectorBundleOfRank_pullback_cokernel_cotangentMap`: the same for
  its pullback along any morphism.

## References

* The Stacks Project, *Morphisms of Schemes*, Section 29.34 (smooth morphisms), including
  Lemma 29.34.12 (Tag 02G1): differentials of a smooth morphism are finite locally free.
* The Stacks Project, Tag 0FJB: determinants of short exact sequences.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
  [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]

section Smooth

variable [Smooth f]

/-- For a smooth morphism `f`, the cotangent map is injective on the sections over every affine
open `U` mapping into an affine open `V`: there it is the base-change map
`Γ(X, U) ⊗[Γ(Y, V)] Ω[Γ(Y, V)⁄R] ⟶ Ω[Γ(X, U)⁄R]`, whose kernel is the image of the vanishing
cotangent homology `H¹(L_{Γ(X, U)/Γ(Y, V)})`. -/
theorem injective_cotangentMap_app_of_smooth (V : Y.affineOpens) {U : X.Opens}
    (hU : IsAffineOpen U) (hUV : U ≤ f ⁻¹ᵁ V.val) :
    Function.Injective ((cotangentMap R f).app U) := by
  let U' : X.affineOpens := ⟨U, hU⟩
  let : Algebra R Γ(Y, V) := ((Y.baseRingToStructurePresheaf R).app (op V.val)).hom.toAlgebra
  let : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  let : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V.val U hUV).hom.toAlgebra
  have : IsScalarTower R Γ(Y, V) Γ(X, U) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE R f V.val U hUV
  have : Algebra.Smooth Γ(Y, V) Γ(X, U) := HasRingHomProperty.appLE @Smooth f ‹_› V U' hUV
  -- Under the identifications of sections with Kähler modules, the cotangent map is
  -- `KaehlerDifferential.mapBaseChange`.
  have hcomp : (cotangentMap R f).app U ∘ pullbackRelativeDifferentialsSectionsEquiv R f V U' hUV =
      relativeDifferentialsSectionsEquiv R X U' ∘
        KaehlerDifferential.mapBaseChange R Γ(Y, V) Γ(X, U) :=
    funext (cotangentMap_app_pullbackRelativeDifferentialsSectionsEquiv R f V U' hUV)
  have hinj : Function.Injective (relativeDifferentialsSectionsEquiv R X U' ∘
      KaehlerDifferential.mapBaseChange R Γ(Y, V) Γ(X, U)) :=
    (LinearEquiv.injective _).comp
      (injective_mapBaseChange_of_subsingleton_h1Cotangent R Γ(Y, V) Γ(X, U))
  rw [← hcomp] at hinj
  exact (Function.Injective.of_comp_iff' _ (LinearEquiv.bijective _)).mp hinj

/-- **The cotangent map of a smooth morphism is a monomorphism**: for smooth `f`, the map
`f^* Ω_{Y/R} ⟶ Ω_{X/R}` is injective on the sections over every open of `X`. -/
instance mono_cotangentMap_of_smooth : Mono (cotangentMap R f) := by
  refine (SheafOfModules.forget _).mono_of_mono_map
    (_root_.PresheafOfModules.mono_of_injective fun W ↦ ?_)
  induction W with | op W => ?_
  -- The component of the underlying morphism of presheaves of modules at `op W` is
  -- `(cotangentMap R f).app W` by definition (`Scheme.Modules.Hom.app`).
  change Function.Injective ((cotangentMap R f).app W)
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hcover : ⨆ V : Y.affineOpens, f ⁻¹ᵁ V.val = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top Y, Scheme.Hom.preimage_top]
  -- A section vanishes if it vanishes on the affine opens mapping into affine opens of `Y`, and
  -- there the cotangent map is injective.
  refine Scheme.Modules.sections_ext_of_iSup_eq_top hcover fun U hU V hUV hUW ↦ ?_
  refine injective_cotangentMap_app_of_smooth R f V hU hUV ?_
  rw [Scheme.Modules.Hom.naturality_apply, ha, map_zero, map_zero, map_zero]

omit [Smooth f] in
/-- **The cotangent sequence is short exact if the cotangent map is a monomorphism**:
`0 ⟶ f^* Ω_{Y/R} ⟶ Ω_{X/R} ⟶ Ω_{X/Y} ⟶ 0`, where `Ω_{X/Y}` is the cokernel of the cotangent
map. This applies to smooth morphisms by `mono_cotangentMap_of_smooth`. -/
theorem shortExact_cotangentMap [Mono (cotangentMap R f)] :
    (ShortComplex.mk (cotangentMap R f) (cokernel.π _) (cokernel.condition _)).ShortExact :=
  cokernelSequence_shortExact (cotangentMap R f)

/-- The cotangent sequence of a smooth morphism remains short exact after replacing its terms by
equal `𝒪_X`-modules, such as the underlying sheaves of bundled finite locally free sheaves. -/
lemma shortExact_cotangentMap_of_eq {A B C : X.Modules}
    (hA : A = (Scheme.Modules.pullback f).obj (Y.relativeDifferentials R))
    (hB : B = X.relativeDifferentials R) (hC : C = cokernel (cotangentMap R f)) :
    (ShortComplex.mk (eqToHom hA ≫ cotangentMap R f ≫ eqToHom hB.symm)
      (eqToHom hB ≫ cokernel.π _ ≫ eqToHom hC.symm) (by simp)).ShortExact := by
  subst hA hB hC
  simpa using shortExact_cotangentMap R f

/-- For a smooth morphism `f`, the sheaf of relative differentials `Ω_{X/Y}`, the cokernel of the
cotangent map, is finite locally free: over compatible affine opens `U ⊆ f⁻¹ V` its sections are
the Kähler differentials `Ω[Γ(X, U)⁄Γ(Y, V)]` of a smooth algebra. -/
theorem isFiniteLocallyFree_cokernel_cotangentMap :
    Scheme.Modules.isFiniteLocallyFree X (cokernel (cotangentMap R f)) := by
  refine (cokernel (cotangentMap R f)).isFiniteLocallyFree_of_finite_projective_sections
    (fun p : {p : Y.affineOpens × X.affineOpens // p.2.val ≤ f ⁻¹ᵁ p.1.val} ↦ p.val.2.val)
    (fun p ↦ p.val.2.property) (eq_top_iff.mpr fun x _ ↦ ?_) fun ⟨⟨V, U⟩, hUV⟩ ↦ ?_
  · obtain ⟨V, hV, hfxV, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (f x))
    obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset (f.mem_preimage.mpr hfxV)
    exact Opens.mem_iSup.mpr ⟨⟨(⟨V, hV⟩, ⟨U, hU⟩), hUV⟩, hxU⟩
  · let : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V.val U.val hUV).hom.toAlgebra
    have : Algebra.Smooth Γ(Y, V) Γ(X, U) := HasRingHomProperty.appLE @Smooth f ‹_› V U hUV
    let e := cotangentCokernelSectionsEquiv R f V U hUV
    exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩

omit [Smooth f] in
/-- For a morphism `f` smooth of relative dimension `r`, the sheaf of relative differentials
`Ω_{X/Y}`, the cokernel of the cotangent map, is a vector bundle of rank `r`. Smoothness of `X` and
`Y` over `Spec R` is not needed. -/
theorem isVectorBundleOfRank_cokernel_cotangentMap (r : ℕ) [SmoothOfRelativeDimension r f] :
    Scheme.Modules.isVectorBundleOfRank X r (cokernel (cotangentMap R f)) := by
  have := SmoothOfRelativeDimension.smooth r f
  refine Scheme.Modules.isVectorBundleOfRank_iff.mpr
    ⟨isFiniteLocallyFree_cokernel_cotangentMap R f,
      (FiniteLocallyFreeSheaf.isConstantRank_iff _ r).mpr fun x ↦ ?_⟩
  -- Around `x`, the sections are the Kähler differentials of a standard smooth algebra of relative
  -- dimension `r`, which are free of rank `r`.
  obtain ⟨V, hV, U, hU, hx, e, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := r) (f := f) x
  let : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension r Γ(Y, V) Γ(X, U) := hf
  have : Algebra.IsStandardSmooth Γ(Y, V) Γ(X, U) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth r
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  let b := Module.Free.chooseBasis Γ(X, U) Ω[Γ(X, U)⁄Γ(Y, V)]
  rw [FiniteLocallyFreeSheaf.rank_apply_eq_natCard_of_basis_sections
      ⟨_, isFiniteLocallyFree_cokernel_cotangentMap R f⟩ hU hx
      (b.map (cotangentCokernelSectionsEquiv R f ⟨V, hV⟩ ⟨U, hU⟩ e)),
    Nat.card, b.mk_eq_rank'',
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential r,
    Cardinal.toNat_natCast]

/-- The sheaf of relative differentials `Ω_{X/Y}` of a smooth morphism `f`, the cokernel of the
cotangent map `f^* Ω_{Y/R} ⟶ Ω_{X/R}`, as a finite locally free sheaf. -/
def FiniteLocallyFreeSheaf.cotangentCokernel : FiniteLocallyFreeSheaf X :=
  ⟨cokernel (cotangentMap R f), isFiniteLocallyFree_cokernel_cotangentMap R f⟩

/-- The underlying sheaf of `FiniteLocallyFreeSheaf.cotangentCokernel R f` is the cokernel of the
cotangent map. -/
@[simp]
lemma FiniteLocallyFreeSheaf.cotangentCokernel_obj :
    (FiniteLocallyFreeSheaf.cotangentCokernel R f).obj = cokernel (cotangentMap R f) :=
  (rfl)

/-- **Additivity of the rank in the cotangent sequence.** For a smooth morphism `f` of schemes
smooth over `Spec R`, the rank of `Ω_{X/R}` at `x` is the rank of `Ω_{Y/R}` at `f x` plus the
rank of `Ω_{X/Y}` at `x`. -/
theorem FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply_eq_add
    [Smooth (X ↘ Spec (.of R))] [Smooth (Y ↘ Spec (.of R))] (x : X) :
    (FiniteLocallyFreeSheaf.relativeDifferentials R X).rank x =
      (FiniteLocallyFreeSheaf.relativeDifferentials R Y).rank (f x) +
        (FiniteLocallyFreeSheaf.cotangentCokernel R f).rank x := by
  rw [← FiniteLocallyFreeSheaf.rank_pullback_apply]
  exact FiniteLocallyFreeSheaf.rank_apply_of_shortExact (shortExact_cotangentMap_of_eq R f
    (by rw [FiniteLocallyFreeSheaf.pullback_obj_obj,
      FiniteLocallyFreeSheaf.relativeDifferentials_obj])
    (FiniteLocallyFreeSheaf.relativeDifferentials_obj R X)
    (FiniteLocallyFreeSheaf.cotangentCokernel_obj R f)) x

/-- **The canonical line comparison of a smooth morphism, in locally constant rank.** For a smooth
morphism `f : X ⟶ Y` over `Spec R`, with `X` and `Y` smooth over `Spec R`, the determinant of the
cotangent sequence `0 ⟶ f^* Ω_{Y/R} ⟶ Ω_{X/R} ⟶ Ω_{X/Y} ⟶ 0` gives
`f^* (det Ω_{Y/R}) ⊗ det Ω_{X/Y} ≅ det Ω_{X/R}`, with the base factor first, between the
determinants `FiniteLocallyFreeSheaf.det` through which the canonical line `det Ω_{X/R}` is
defined: the pullback of the determinant (`FiniteLocallyFreeSheaf.pullbackDetIso`) followed by the
determinant of an extension (`FiniteLocallyFreeSheaf.detShortExactIso`). Unlike
`determinantCotangentIso`, no relative dimensions are fixed. -/
def detCotangentIso [Smooth (X ↘ Spec (.of R))] [Smooth (Y ↘ Spec (.of R))] :
    InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback f).obj (FiniteLocallyFreeSheaf.relativeDifferentials R Y).det)
        (FiniteLocallyFreeSheaf.cotangentCokernel R f).det ≅
      (FiniteLocallyFreeSheaf.relativeDifferentials R X).det :=
  InvertibleSheaf.tensorProductCongrLeft
      (FiniteLocallyFreeSheaf.pullbackDetIso f
        (FiniteLocallyFreeSheaf.relativeDifferentials R Y)) ≪≫
    FiniteLocallyFreeSheaf.detShortExactIso (shortExact_cotangentMap_of_eq R f
      (by rw [FiniteLocallyFreeSheaf.pullback_obj_obj,
        FiniteLocallyFreeSheaf.relativeDifferentials_obj])
      (FiniteLocallyFreeSheaf.relativeDifferentials_obj R X)
      (FiniteLocallyFreeSheaf.cotangentCokernel_obj R f))

/-- `detCotangentIso` is the pullback comparison for the determinant of `Ω_{Y/R}` on the first
factor, followed by the determinant of the cotangent sequence, written between the bundled finite
locally free sheaves. -/
lemma detCotangentIso_def [Smooth (X ↘ Spec (.of R))] [Smooth (Y ↘ Spec (.of R))] :
    detCotangentIso R f =
      InvertibleSheaf.tensorProductCongrLeft
          (FiniteLocallyFreeSheaf.pullbackDetIso f
            (FiniteLocallyFreeSheaf.relativeDifferentials R Y)) ≪≫
        FiniteLocallyFreeSheaf.detShortExactIso (shortExact_cotangentMap_of_eq R f
          (by rw [FiniteLocallyFreeSheaf.pullback_obj_obj,
            FiniteLocallyFreeSheaf.relativeDifferentials_obj])
          (FiniteLocallyFreeSheaf.relativeDifferentials_obj R X)
          (FiniteLocallyFreeSheaf.cotangentCokernel_obj R f)) :=
  (rfl)

section FixedRank

variable (n r : ℕ) [SmoothOfRelativeDimension n (Y ↘ Spec (.of R))]
  [SmoothOfRelativeDimension (n + r) (X ↘ Spec (.of R))]

/-- The sheaf of relative differentials `Ω_{X/Y}` of a smooth morphism `f`, when `Y` and `X` are
smooth over `Spec R` of relative dimensions `n` and `n + r`, as a finite locally free sheaf of
constant rank `r`. -/
def FiniteLocallyFreeSheaf.FixedRank.cotangentCokernel : FiniteLocallyFreeSheaf.FixedRank X r :=
  haveI := SmoothOfRelativeDimension.smooth n (Y ↘ Spec (.of R))
  haveI := SmoothOfRelativeDimension.smooth (n + r) (X ↘ Spec (.of R))
  ⟨FiniteLocallyFreeSheaf.cotangentCokernel R f,
    (FiniteLocallyFreeSheaf.isConstantRank_iff _ r).mpr fun x ↦ by
      have h := FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply_eq_add R f x
      rw [FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply R (n + r),
        FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply R n] at h
      omega⟩

/-- The underlying sheaf of `FiniteLocallyFreeSheaf.FixedRank.cotangentCokernel R f n r` is the
cokernel of the cotangent map. -/
@[simp]
lemma FiniteLocallyFreeSheaf.FixedRank.cotangentCokernel_obj_obj :
    (FiniteLocallyFreeSheaf.FixedRank.cotangentCokernel R f n r).obj.obj =
      cokernel (cotangentMap R f) :=
  (rfl)

/-- The cotangent sequence of a smooth morphism, written between the bundled sheaves
`f^* Ω_{Y/R}`, `Ω_{X/R}` and `Ω_{X/Y}` of constant ranks `n`, `n + r` and `r`, is short exact. The
`eqToHom`s identify the underlying sheaves of the bundled sheaves with `f^* Ω_{Y/R}`, `Ω_{X/R}`
and the cokernel of the cotangent map. -/
theorem shortExact_cotangentMap_fixedRank :
    (ShortComplex.mk
      (eqToHom (by simp) ≫ cotangentMap R f ≫ eqToHom (by simp) :
        ((FiniteLocallyFreeSheaf.FixedRank.pullback f).obj
          (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials R Y n)).obj.obj ⟶
          (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials R X (n + r)).obj.obj)
      (eqToHom (by simp) ≫ cokernel.π (cotangentMap R f) ≫ eqToHom (by simp) :
        (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials R X (n + r)).obj.obj ⟶
          (FiniteLocallyFreeSheaf.FixedRank.cotangentCokernel R f n r).obj.obj)
      (by simp)).ShortExact :=
  shortExact_cotangentMap_of_eq R f _ _
    (FiniteLocallyFreeSheaf.FixedRank.cotangentCokernel_obj_obj R f n r)

/-- **The canonical line comparison of a smooth morphism.** Let `f : X ⟶ Y` be a smooth morphism
over `Spec R`, with `Y` and `X` smooth over `Spec R` of relative dimensions `n` and `n + r`. The
determinant of the cotangent sequence `0 ⟶ f^* Ω_{Y/R} ⟶ Ω_{X/R} ⟶ Ω_{X/Y} ⟶ 0` gives
`f^* (det Ω_{Y/R}) ⊗ det Ω_{X/Y} ≅ det Ω_{X/R}`, with the base factor first: the pullback of the
determinant (`FiniteLocallyFreeSheaf.pullbackDeterminantIso`) followed by the determinant of an
extension (`FiniteLocallyFreeSheaf.determinantShortExactIso`), which wedges the pulled-back base
forms in front of lifts of the relative forms. -/
def determinantCotangentIso :
    InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.determinant Y n).obj
          (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials R Y n)))
        ((FiniteLocallyFreeSheaf.determinant X r).obj
          (FiniteLocallyFreeSheaf.FixedRank.cotangentCokernel R f n r)) ≅
      (FiniteLocallyFreeSheaf.determinant X (n + r)).obj
        (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials R X (n + r)) :=
  InvertibleSheaf.tensorProductCongrLeft
      ((FiniteLocallyFreeSheaf.pullbackDeterminantIso f n).app _) ≪≫
    FiniteLocallyFreeSheaf.determinantShortExactIso (shortExact_cotangentMap_fixedRank R f n r)

/-- `determinantCotangentIso` is the pullback comparison for the determinant of `Ω_{Y/R}` on the
first factor, followed by the determinant of the cotangent sequence, written between the bundled
sheaves of constant rank. -/
lemma determinantCotangentIso_def :
    determinantCotangentIso R f n r =
      InvertibleSheaf.tensorProductCongrLeft
          ((FiniteLocallyFreeSheaf.pullbackDeterminantIso f n).app _) ≪≫
        FiniteLocallyFreeSheaf.determinantShortExactIso
          (shortExact_cotangentMap_fixedRank R f n r) :=
  (rfl)

/-- **The canonical class of a smooth morphism.** For a smooth morphism `f : X ⟶ Y` over
`Spec R`, with `Y` and `X` smooth over `Spec R` of relative dimensions `n` and `n + r`, the class
of `det Ω_{X/R}` in the Picard group is the pullback of the class of `det Ω_{Y/R}` times the class
of `det Ω_{X/Y}`. -/
theorem LineBundleClass.mk_determinant_relativeDifferentials :
    LineBundleClass.mk ((FiniteLocallyFreeSheaf.determinant X (n + r)).obj
        (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials R X (n + r))) =
      LineBundleClass.pullback f (LineBundleClass.mk ((FiniteLocallyFreeSheaf.determinant Y n).obj
          (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials R Y n))) *
        LineBundleClass.mk ((FiniteLocallyFreeSheaf.determinant X r).obj
          (FiniteLocallyFreeSheaf.FixedRank.cotangentCokernel R f n r)) := by
  rw [LineBundleClass.pullback_mk, ← LineBundleClass.mk_tensorProduct,
    LineBundleClass.mk_eq_mk_iff]
  exact ⟨(ObjectProperty.ι _).mapIso (determinantCotangentIso R f n r).symm⟩

end FixedRank

end Smooth

end

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

/-! ### The pullback of the cotangent sequence -/

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open AlgebraicGeometry.Scheme.Modules (isVectorBundleOfRank)

universe u

variable (R : Type u) [CommRing R] {X Y Y' : Scheme.{u}} {i : X ⟶ Y} {i' : X ⟶ Y'} {p : Y' ⟶ Y}
  [Y.Over (Spec (.of R))] [Y'.Over (Spec (.of R))] [p.IsOver (Spec (.of R))]

/-- The pulled-back cotangent map of `p` is killed by the projection onto the pullback of
`Ω_{Y'/Y}`. -/
@[reassoc (attr := simp)]
theorem pullbackCotangentMap_comp_map_cokernel_π (h : i' ≫ p = i) :
    pullbackCotangentMap R p h ≫
      (Scheme.Modules.pullback i').map (cokernel.π (cotangentMap R p)) = 0 := by
  rw [pullbackCotangentMap_def, Category.assoc, ← Functor.map_comp, cokernel.condition,
    Functor.map_zero, comp_zero]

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
    ((Scheme.Modules.pullbackCompIsoOfEq h).app (Y.relativeDifferentials R))
    (Iso.refl ((Scheme.Modules.pullback i').obj (Y'.relativeDifferentials R)))
    (Iso.refl ((Scheme.Modules.pullback i').obj (cokernel (cotangentMap R p)))) ?_ ?_) hS
  · simp [pullbackCotangentMap_def]
  · simp

variable (p) in
/-- Let `p : Y' ⟶ Y` be smooth of relative dimension `r`. The pullback of `Ω_{Y'/Y}` along any
morphism `i' : X ⟶ Y'` is a vector bundle of rank `r`. -/
theorem isVectorBundleOfRank_pullback_cokernel_cotangentMap (i' : X ⟶ Y') (r : ℕ)
    [SmoothOfRelativeDimension r p] :
    isVectorBundleOfRank X r
      ((Scheme.Modules.pullback i').obj (cokernel (cotangentMap R p))) :=
  Scheme.Modules.isVectorBundleOfRank_pullback i' (isVectorBundleOfRank_cokernel_cotangentMap R p r)

variable (p) in
/-- Let `p : Y' ⟶ Y` be a smooth morphism between schemes smooth over `Spec R`, of relative
dimensions `n + r` and `n`. The pullback of `Ω_{Y'/Y}` to `X` is a vector bundle of rank `r`. -/
theorem isVectorBundleOfRank_pullback_cokernel_cotangentMap_of_add_eq (i' : X ⟶ Y') [Smooth p]
    {n r m : ℕ} [SmoothOfRelativeDimension n (Y ↘ Spec (.of R))]
    [SmoothOfRelativeDimension m (Y' ↘ Spec (.of R))] (h : n + r = m) :
    isVectorBundleOfRank X r
      ((Scheme.Modules.pullback i').obj (cokernel (cotangentMap R p))) := by
  subst h
  rw [← FixedRank.cotangentCokernel_obj_obj R p n r]
  exact Scheme.Modules.isVectorBundleOfRank_pullback i'
    (FixedRank.cotangentCokernel R p n r).isVectorBundleOfRank_obj_obj

end AlgebraicGeometry.Scheme.Hom
