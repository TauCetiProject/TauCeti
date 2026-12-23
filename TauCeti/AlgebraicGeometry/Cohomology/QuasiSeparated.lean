/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.FiniteCover
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Modules.Tilde
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Uniform vanishing of quasi-coherent cohomology on quasi-compact quasi-separated schemes

On a quasi-compact and quasi-separated scheme `X` there is a bound `N`, depending only on `X`,
such that `Hⁿ(X, F) = 0` for every quasi-coherent `F` and every `n ≥ N`. Consequently, for a
quasi-compact and quasi-separated morphism `f : X ⟶ S` to an affine scheme, the cohomology of
quasi-coherent modules on `X` vanishes in a range depending only on `f`, and the higher direct
images `Rⁿ f_* F` of quasi-coherent modules vanish in such a range when `S` is quasi-compact.
In the latter case a single bound also works after arbitrary base change.
Over a base that is not quasi-compact no uniform bound need exist, but the bound is local on the
base: over every quasi-compact open `U` of an arbitrary base, in particular over every affine open,
the restrictions `(Rⁿ f_* F)|_U` vanish in a range depending only on `f` and `U`. Indeed `Rⁿ f_*`
commutes with restriction to `U` (`Scheme.Hom.higherDirectImageRestrictIso`), and the
restriction `f ∣_ U` of `f` is again quasi-compact and quasi-separated, with quasi-compact target.
Likewise, for an affine open `U` of an arbitrary base, the preimage `f⁻¹ U` is a quasi-compact
quasi-separated open (`Scheme.Hom.isCompact_preimage`, `Scheme.Hom.isQuasiSeparated_preimage`), so
`Scheme.Modules.exists_subsingleton_cohomologyOn_of_isCompact` bounds the cohomology there.

The proof follows the Stacks Project. A quasi-compact open `W` of an affine open `U` is a finite
union of `r` basic opens of `U`; their finite intersections are again basic opens, hence affine,
so Serre's vanishing theorem and the bound for finite Leray covers give `Hⁿ(W, F) = 0` for
`n ≥ r`. A quasi-compact open of a quasi-separated scheme is a finite union of affine opens. If
`Hⁿ(W, F)` vanishes for `n ≥ N₁` and `Hⁿ(W ⊓ U, F)` for `n ≥ N₂`, where `U` is an affine open,
then the Mayer–Vietoris sequence makes `Hⁿ(W ⊔ U, F)` vanish for `n ≥ max N₁ (N₂ + 1)`.
Quasi-separation makes `W ⊓ U` a quasi-compact open of the affine open `U`, which is the first
case. Both steps survive intersecting with the basic open `D(g)` of a section `g` over an open
containing `W`, so the bounds hold uniformly on `W ⊓ D(g)`. For higher direct images, choose bounds
for schemes affine over the preimages `f⁻¹ U` of a finite affine cover of `S`. On the new base,
affine opens lying over these charts form a basis, and their preimages are affine over the
corresponding `f⁻¹ U`. Applying the bounds on that basis gives uniform vanishing after base change.

## Main declarations

* `Scheme.Modules.exists_subsingleton_cohomologyOn_inf_basicOpen_of_le_isAffineOpen`:
  a uniform vanishing bound for quasi-coherent cohomology on `W ⊓ D(g)`, for `W` a quasi-compact
  open contained in an affine open and `g` a section over an open containing `W`;
* `Scheme.Modules.exists_subsingleton_cohomologyOn_inf_basicOpen_of_isCompact`:
  a uniform vanishing bound on `W ⊓ D(g)`, for `W` a quasi-compact and quasi-separated open, and
  its case `g = 1`, `Scheme.Modules.exists_subsingleton_cohomologyOn_of_isCompact`;
* `Scheme.Modules.exists_subsingleton_cohomology`: a uniform vanishing bound on a quasi-compact
  quasi-separated scheme;
* `Scheme.Modules.exists_subsingleton_cohomology_of_isAffineHom`: the same bound works on every
  scheme affine over a fixed quasi-compact quasi-separated scheme, with arbitrary quasi-coherent
  coefficients;
* `Scheme.Hom.exists_subsingleton_cohomology_of_isAffine`: the bound for the source of a
  quasi-compact quasi-separated morphism to an affine scheme;
* `Scheme.Hom.exists_isZero_higherDirectImage_of_isPullback`: uniform vanishing of higher direct
  images after arbitrary base change, with one bound depending only on the original morphism;
* `Scheme.Hom.exists_isZero_higherDirectImage`: the higher direct images along a quasi-compact
  quasi-separated morphism to a quasi-compact scheme vanish in a range depending only on the
  morphism;
* `Scheme.Hom.exists_isZero_restrict_higherDirectImage_of_isCompact`: over an arbitrary base, the
  restrictions of these higher direct images to a quasi-compact open `U` vanish in a range
  depending only on the morphism and `U`.

## References

* The Stacks Project, Lemmas 30.4.2–30.4.6 (tag 01XH).
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- **Uniform vanishing on a quasi-compact open of an affine open.** Let `W` be a quasi-compact
open contained in an affine open `U` of a scheme `X`. Then there is a bound `N`, independent of
the coefficients and of the section `g` over an open `V ⊇ W`, such that `Hⁿ(W ∩ D(g), M) = 0` for
every quasi-coherent `M` and every `n ≥ N`. Stacks, Lemma 30.4.2 (01XD). -/
theorem exists_subsingleton_cohomologyOn_inf_basicOpen_of_le_isAffineOpen {U W : X.Opens}
    (hU : IsAffineOpen U) (hW : IsCompact (W : Set X)) (hWU : W ≤ U) :
    ∃ N : ℕ, ∀ (V : X.Opens), W ≤ V → ∀ (g : Γ(X, V)) (M : X.Modules) [M.IsQuasicoherent]
      (n : ℕ), N ≤ n → Subsingleton (cohomologyOn M n (W ⊓ X.basicOpen g)) := by
  classical
  -- Cover `W` by finitely many basic opens of `U` contained in `W`.
  let ι := {f : Γ(X, U) // X.basicOpen f ≤ W}
  obtain ⟨s, hsW⟩ := hU.exists_finset_sup_basicOpen_eq hW hWU
  rcases s.eq_empty_or_nonempty with rfl | hne
  · -- The empty open is affine.
    refine ⟨1, fun V _ g M _ n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [← hsW, Finset.sup_empty, bot_inf_eq]
    exact subsingleton_cohomologyOn_succ_of_isAffineOpen M (isAffineOpen_bot X) m
  refine ⟨s.card, fun V hWV g M _ n hn ↦ ?_⟩
  have hsW' : s.sup (fun i : ι ↦ X.basicOpen i.val ⊓ X.basicOpen g) = W ⊓ X.basicOpen g := by
    rw [← Finset.sup_inf_distrib_right, hsW]
  rw [← hsW']
  refine subsingleton_cohomologyOn_sup_of_card_le M hne _ (fun t _ ht i ↦ ?_) n hn
  -- A nonempty finite intersection of basic opens of `U` is a basic open `D(f)` of `U`, and
  -- `D(f) ⊓ D(g)` is the basic open of the affine open `D(f) ⊆ V` cut out by `g`.
  obtain ⟨f, hf⟩ : t.inf (fun i : ι ↦ X.basicOpen i.val) ∈
      Set.range fun f : Γ(X, U) ↦ X.basicOpen f := by
    rw [← Finset.inf'_eq_inf ht]
    exact Finset.inf'_mem _ Scheme.inf_mem_range_basicOpen _ ht _ fun i _ ↦ ⟨i.val, rfl⟩
  obtain ⟨j, hj⟩ := ht
  have hfV : X.basicOpen f ≤ V := by
    rw [show X.basicOpen f = _ from hf]
    exact (Finset.inf_le hj).trans (j.property.trans hWV)
  have hinf : t.inf (fun i : ι ↦ X.basicOpen i.val ⊓ X.basicOpen g) =
      t.inf (fun i : ι ↦ X.basicOpen i.val) ⊓ X.basicOpen g :=
    (Finset.inf_inf (f := fun i : ι ↦ X.basicOpen i.val) (g := fun _ ↦ X.basicOpen g)).trans
      (congrArg _ (Finset.inf_const ⟨j, hj⟩ _))
  rw [hinf, ← show X.basicOpen f = _ from hf, ← Scheme.basicOpen_res X g (homOfLE hfV).op]
  exact subsingleton_cohomologyOn_succ_of_isAffineOpen M ((hU.basicOpen f).basicOpen _) i

/-- **Uniform vanishing on a quasi-compact quasi-separated open.** If `W` is a quasi-compact and
quasi-separated open of a scheme `X`, there is a bound `N`, independent of the coefficients and
of the section `g` over an open `V ⊇ W`, such that `Hⁿ(W ∩ D(g), M) = 0` for every
quasi-coherent `M` and every `n ≥ N`. Stacks, Section 30.4 (01XH). -/
theorem exists_subsingleton_cohomologyOn_inf_basicOpen_of_isCompact {W : X.Opens}
    (hW : IsCompact (W : Set X)) (hW' : IsQuasiSeparated (W : Set X)) :
    ∃ N : ℕ, ∀ (V : X.Opens), W ≤ V → ∀ (g : Γ(X, V)) (M : X.Modules) [M.IsQuasicoherent]
      (n : ℕ), N ≤ n → Subsingleton (cohomologyOn M n (W ⊓ X.basicOpen g)) := by
  revert hW'
  refine compact_open_induction_on (P := fun W ↦ IsQuasiSeparated (W : Set X) → ∃ N : ℕ,
    ∀ (V : X.Opens), W ≤ V → ∀ (g : Γ(X, V)) (M : X.Modules) [M.IsQuasicoherent] (n : ℕ),
      N ≤ n → Subsingleton (cohomologyOn M n (W ⊓ X.basicOpen g))) W hW
    (fun _ ↦ exists_subsingleton_cohomologyOn_inf_basicOpen_of_le_isAffineOpen
      (isAffineOpen_bot X) isCompact_empty le_rfl) fun W hW U ih hWU' ↦ ?_
  obtain ⟨N₁, hN₁⟩ := ih (hWU'.of_subset Set.subset_union_left)
  -- By quasi-separation, `W ⊓ U` is a quasi-compact open of the affine open `U`.
  obtain ⟨N₂, hN₂⟩ := exists_subsingleton_cohomologyOn_inf_basicOpen_of_le_isAffineOpen U.property
    (hWU' _ _ Set.subset_union_left W.isOpen hW Set.subset_union_right U.val.isOpen
        U.property.isCompact)
    (inf_le_right : W ⊓ U.val ≤ U.val)
  refine ⟨max N₁ (N₂ + 1), fun V hV g M _ n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- `U ⊓ D(g)` is a basic open of the affine open `U`.
  have hUg : IsAffineOpen (U.val ⊓ X.basicOpen g) := by
    rw [← Scheme.basicOpen_res X g (homOfLE (le_sup_right.trans hV)).op]
    exact U.property.basicOpen _
  rw [inf_sup_right]
  refine subsingleton_cohomologyOn_sup_succ M m ?_
    (hN₁ V (le_sup_left.trans hV) g M (m + 1) (by omega))
    (subsingleton_cohomologyOn_succ_of_isAffineOpen M hUg m)
  rw [inf_inf_inf_comm, inf_idem]
  exact hN₂ V (inf_le_left.trans (le_sup_left.trans hV)) g M m (by omega)

/-- **Uniform vanishing on a quasi-compact quasi-separated open.** If `W` is a quasi-compact and
quasi-separated open of a scheme `X`, there is a bound `N`, independent of the coefficients, such
that `Hⁿ(W, M) = 0` for every quasi-coherent `M` and every `n ≥ N`. Stacks, Section 30.4
(01XH). -/
theorem exists_subsingleton_cohomologyOn_of_isCompact {W : X.Opens} (hW : IsCompact (W : Set X))
    (hW' : IsQuasiSeparated (W : Set X)) :
    ∃ N : ℕ, ∀ (M : X.Modules) [M.IsQuasicoherent] (n : ℕ), N ≤ n →
      Subsingleton (cohomologyOn M n W) := by
  obtain ⟨N, hN⟩ := exists_subsingleton_cohomologyOn_inf_basicOpen_of_isCompact hW hW'
  exact ⟨N, fun M _ n hn ↦ by
    simpa only [Scheme.basicOpen_one, inf_top_eq] using hN ⊤ le_top 1 M n hn⟩

/-- **Uniform vanishing on a quasi-compact quasi-separated scheme.** On a quasi-compact and
quasi-separated scheme `X` there is a bound `N` such that `Hⁿ(X, M) = 0` for every quasi-coherent
`M` and every `n ≥ N`. Stacks, Section 30.4 (01XH). -/
theorem exists_subsingleton_cohomology (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X] :
    ∃ N : ℕ, ∀ (M : X.Modules) [M.IsQuasicoherent] (n : ℕ), N ≤ n →
      Subsingleton (Cohomology M n) := by
  obtain ⟨N, hN⟩ := exists_subsingleton_cohomologyOn_of_isCompact (X := X) (W := ⊤)
    isCompact_univ (.of_quasiSeparatedSpace _)
  exact ⟨N, fun M _ n hn ↦ have := hN M n hn
    (cohomologyOnTopIso M n).symm.addCommGroupIsoToAddEquiv.toEquiv.subsingleton⟩

/-- A quasi-compact quasi-separated scheme `X` gives a single bound on quasi-coherent
cohomology for all schemes affine over `X`. The bound applies, in particular, to every
scalar extension of `X` over an affine base. -/
theorem exists_subsingleton_cohomology_of_isAffineHom (X : Scheme.{u})
    [CompactSpace X] [QuasiSeparatedSpace X] :
    ∃ b : ℕ, ∀ {Y : Scheme.{u}} (g : Y ⟶ X) [IsAffineHom g]
      (N : Y.Modules) [N.IsQuasicoherent] (n : ℕ), b ≤ n → Subsingleton (Cohomology N n) := by
  obtain ⟨b, hb⟩ := exists_subsingleton_cohomology X
  refine ⟨b, fun g _ N _ n hn ↦ ?_⟩
  let e := (g.cohomologyPushforwardIsoOfIsAffineHom N n).addCommGroupIsoToAddEquiv
  exact e.toEquiv.subsingleton_congr.mp (hb ((pushforward g).obj N) n hn)

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry.Scheme.Modules

/-- **Uniform vanishing over an affine base.** For a quasi-compact and quasi-separated morphism
`f : X ⟶ S` to an affine scheme, the cohomology of quasi-coherent modules on `X` vanishes in a
range depending only on `f`. Stacks, Lemmas 30.4.1–30.4.6 (01XH). -/
theorem exists_subsingleton_cohomology_of_isAffine {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [IsAffine S] :
    ∃ N : ℕ, ∀ (F : X.Modules) [F.IsQuasicoherent] (p : ℕ), N ≤ p →
      Subsingleton (Cohomology F p) := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := quasiSeparatedSpace_of_quasiSeparated f
  exact Modules.exists_subsingleton_cohomology X

/-- For a quasi-compact quasi-separated morphism to a quasi-compact scheme, one bound
works for higher direct images of arbitrary quasi-coherent modules after every base change.
The new target need not be quasi-compact. -/
theorem exists_isZero_higherDirectImage_of_isPullback {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [CompactSpace S] :
    ∃ N : ℕ, ∀ {X' S' : Scheme.{u}} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X},
      IsPullback g' f' f g → ∀ (F : X'.Modules) [F.IsQuasicoherent] (p : ℕ), N ≤ p →
        IsZero ((f'.higherDirectImage p).obj F) := by
  obtain ⟨s, hs, hsS⟩ :=
    isCompact_iff_finite_and_eq_biUnion_affineOpens (X := S) (U := ⊤).mp isCompact_univ
  have hlocal (U : S.affineOpens) :
      ∃ b : ℕ, ∀ {Y : Scheme.{u}} (a : Y ⟶ (f ⁻¹ᵁ U.val).toScheme) [IsAffineHom a]
        (F : Y.Modules) [F.IsQuasicoherent] (p : ℕ), b ≤ p → Subsingleton (Cohomology F p) := by
    have : CompactSpace (f ⁻¹ᵁ U.val).toScheme :=
      isCompact_iff_compactSpace.mp (f.isCompact_preimage U.property.isCompact)
    have : QuasiSeparatedSpace (f ⁻¹ᵁ U.val).toScheme :=
      (isQuasiSeparated_iff_quasiSeparatedSpace _ (f ⁻¹ᵁ U.val).isOpen).mp
        (f.isQuasiSeparated_preimage U.property.isQuasiSeparated)
    exact Modules.exists_subsingleton_cohomology_of_isAffineHom (f ⁻¹ᵁ U.val).toScheme
  choose N hN using hlocal
  obtain ⟨M, hM⟩ := (hs.image N).bddAbove
  refine ⟨max M 1, fun {X' S' f' g g'} H F _ p hp ↦ ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := le_max_right M 1; omega⟩
  have hB : Opens.IsBasis {V : S'.Opens | IsAffineOpen V ∧ ∃ U ∈ s, V ≤ g ⁻¹ᵁ U.val} := by
    refine Opens.isBasis_iff_nbhd.mpr fun {O x} hx ↦ ?_
    obtain ⟨U, hU, hxU⟩ : ∃ U ∈ s, g x ∈ U.val := by
      have : g x ∈ (⊤ : S.Opens) := trivial
      rw [hsS] at this
      simpa using this
    obtain ⟨V, hV, hxV, hVO⟩ :=
      Opens.isBasis_iff_nbhd.mp S'.isBasis_affineOpens (show x ∈ O ⊓ g ⁻¹ᵁ U.val from ⟨hx, hxU⟩)
    exact ⟨V, ⟨hV, U, hU, hVO.trans inf_le_right⟩, hxV, hVO.trans inf_le_left⟩
  refine f'.isZero_higherDirectImage_succ_of_isBasis F q hB ?_
  rintro V ⟨hV, U, hU, hVU⟩
  have hR := H.isPullback_resLE_preimage U.property hV hVU
  let a := g'.resLE (f ⁻¹ᵁ U.val) (f' ⁻¹ᵁ V) (H.toCommSq.preimage_le_preimage_of_le hVU)
  have : IsAffineHom a := MorphismProperty.of_isPullback hR.flip
    (inferInstance : IsAffineHom (Spec.map (g.appLE U.val V hVU)))
  have hF := hN U a (F.restrict (f' ⁻¹ᵁ V).ι) (q + 1)
    (by have := hM ⟨U, hU, rfl⟩; omega)
  have e := Modules.cohomologyOnOpensRangeIso (f' ⁻¹ᵁ V).ι F (q + 1)
  rw [Scheme.Opens.opensRange_ι] at e
  exact e.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr hF

/-- **Uniform vanishing of higher direct images over a quasi-compact base.** For a quasi-compact
and quasi-separated morphism `f : X ⟶ S` to a quasi-compact scheme, the higher direct images
`Rᵖ f_* F` of quasi-coherent modules vanish in a range depending only on `f`. Stacks, Section 30.4
(01XH). -/
theorem exists_isZero_higherDirectImage {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f]
    [QuasiSeparated f] [CompactSpace S] :
    ∃ N : ℕ, ∀ (F : X.Modules) [F.IsQuasicoherent] (p : ℕ), N ≤ p →
      IsZero ((f.higherDirectImage p).obj F) := by
  obtain ⟨N, hN⟩ := f.exists_isZero_higherDirectImage_of_isPullback
  exact ⟨N, hN (IsPullback.id_horiz f)⟩

/-- **Uniform vanishing of higher direct images, locally on an arbitrary base.** For a
quasi-compact and quasi-separated morphism `f : X ⟶ S` and a quasi-compact open `U` of `S`, for
instance an affine open, the restrictions `(Rᵖ f_* F)|_U` of the higher direct images of
quasi-coherent modules vanish in a range depending only on `f` and `U`. No uniform bound over all
of `S` need exist when `S` is not quasi-compact. Stacks, Section 30.4 (01XH). -/
theorem exists_isZero_restrict_higherDirectImage_of_isCompact {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] {U : S.Opens} (hU : IsCompact (U : Set S)) :
    ∃ N : ℕ, ∀ (F : X.Modules) [F.IsQuasicoherent] (p : ℕ), N ≤ p →
      IsZero (((f.higherDirectImage p).obj F).restrict U.ι) := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU
  obtain ⟨N, hN⟩ := (f ∣_ U).exists_isZero_higherDirectImage
  exact ⟨N, fun F _ p hp ↦ ((f.higherDirectImageRestrictIso U p).app F).isZero_iff.mpr
    (hN (F.restrict (f ⁻¹ᵁ U).ι) p hp)⟩

end AlgebraicGeometry.Scheme.Hom
