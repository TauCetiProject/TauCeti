/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.RingTheory.Regular.RegularSequence
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Descent.Contraction.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.RingTheory.Regular.Pair

/-!
# Hartogs extension across a closed subset of regular depth two

Let `U` be an open subscheme of a scheme `X` whose inclusion is quasi-compact, and suppose that at
every point `x ∉ U` the maximal ideal of the local ring `𝒪_{X,x}` contains a weakly regular
sequence of length two. Then functions extend uniquely from `U` to `X`, and so do morphisms to
schemes which are affine over a base:

* `Γ(X, V) → Γ(X, V ∩ U)` is an isomorphism for every open `V` of `X`;
* if `X` and `Y` are schemes over `S` and `Y` is affine over `S`, every morphism `U ⟶ Y` over `S`
  extends uniquely to a morphism `X ⟶ Y` over `S`. For `S = X` this says that `Y(X) → Y(U)` is
  bijective for every `X`-affine scheme `Y`.

No Noetherian hypothesis is made. If `𝒪_{X,x}` is Noetherian, the condition at `x` says that its
depth is at least two: `Ideal.exists_isWeaklyRegular_of_le_depth` provides the sequence. The
extension of functions on locally Noetherian schemes, in terms of depth, is also
`AlgebraicGeometry.Scheme.presheaf_map_leTop_bijective_of_two_le_depth`.

This is Lemma 7.2.7 (b) of Česnavičius–Scholze, *Purity for flat cohomology*, with the hypothesis
that `U ⟶ X` is quasi-compact added. Without it the statement is false, even for an affine reduced
`X`; see `TauCeti.Examples.AlgebraicGeometry.Scheme.Hartogs`. Part (a) of the lemma, the uniqueness
of extensions to separated targets, needs only one nonzerodivisor at each `x ∉ U` and no
quasi-compactness; it is
`AlgebraicGeometry.Scheme.Opens.ext_of_ι_comp_eq_of_exists_isSMulRegular`.

On an affine open `V`, let `s` be a function on `V ∩ U` and `I` the ideal of the functions `r` on
`V` such that `r s` extends to `V`. As `V ∩ U` is quasi-compact, `I` contains finitely many
elements whose basic opens cover `V ∩ U`. So a minimal prime of `I`, if there is one, is a point
outside `U`. There the regular pair shows that `s` extends after multiplication by a function not
vanishing at the point, a contradiction; this is
`RingTheory.Sequence.IsWeaklyRegular.exists_smul_mem_range_of_mem_radical_map_colon`.

## Main results

* `AlgebraicGeometry.Scheme.Opens.isIso_ι_app_of_exists_isWeaklyRegular`: restriction of functions
  from any open `V` to `V ∩ U` is an isomorphism.
* `AlgebraicGeometry.Scheme.presheaf_map_leTop_bijective_of_exists_isWeaklyRegular`: restriction
  of global functions to `U` is bijective.
* `AlgebraicGeometry.Scheme.Opens.existsUnique_ι_comp_eq_of_exists_isWeaklyRegular`: morphisms
  over `S` from `U` to a scheme affine over `S` extend uniquely to `X`.

## References

* K. Česnavičius, P. Scholze, *Purity for flat cohomology*, Ann. of Math. 199 (2024), Lemma 7.2.7.
-/

public section

open CategoryTheory TopologicalSpace IsLocalRing RingTheory.Sequence

namespace AlgebraicGeometry

universe u

variable {X Y S : Scheme.{u}}

/-- Let `s` be a function on a quasi-compact open `W` of an affine open `V`. Then `W` is covered by
the basic opens of finitely many functions `r` on `V` such that `r s` extends to `V`. -/
private theorem IsAffineOpen.exists_finset_mul_mem_range {V W : X.Opens} (hV : IsAffineOpen V)
    (hWV : W ≤ V) (hW : IsCompact (W : Set X)) (s : Γ(X, W)) :
    ∃ F : Finset Γ(X, V), (∀ x ∈ W, ∃ r ∈ F, x ∈ X.basicOpen r) ∧
      ∀ r ∈ F, X.basicOpen r ≤ W ∧ ∃ c : Γ(X, V),
        X.presheaf.map (homOfLE hWV).op c = X.presheaf.map (homOfLE hWV).op r * s := by
  -- if `D(r) ⊆ W`, then `rⁿ s` extends to `V` for some `n ≥ 1`, as `W` is quasi-compact
  have hpow (r : Γ(X, V)) (hr : X.basicOpen r ≤ W) : ∃ (n : ℕ) (c : Γ(X, V)),
      X.presheaf.map (homOfLE hWV).op c = X.presheaf.map (homOfLE hWV).op (r ^ (n + 1)) * s := by
    have := hV.isLocalization_basicOpen r
    obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj r (X.presheaf.map (homOfLE hr).op s)
    have hb : X.basicOpen (X.presheaf.map (homOfLE hWV).op r) = X.basicOpen r := by
      rw [Scheme.basicOpen_res, inf_eq_right.2 hr]
    obtain ⟨m, hm⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact X hW
      (X.presheaf.map (homOfLE hWV).op (r ^ n) * s - X.presheaf.map (homOfLE hWV).op c)
      (X.presheaf.map (homOfLE hWV).op r) (by
        have := congrArg (X.presheaf.map (homOfLE hb.le).op) hc
        simp only [RingHom.algebraMap_toAlgebra, map_mul, map_pow, ← CommRingCat.comp_apply,
          ← Functor.map_comp, ← op_comp, homOfLE_comp] at this
        simp only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict, map_sub, map_mul,
          map_pow, ← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
        rw [sub_eq_zero, mul_comm]
        exact this)
    rw [mul_sub, sub_eq_zero] at hm
    exact ⟨m + n, r * (r ^ m * c), by
      rw [pow_succ', pow_add, map_mul, map_mul, map_mul, map_mul, map_pow _ r m, ← hm]
      ring⟩
  choose! n hn using hpow
  obtain ⟨t, ht⟩ := hV.exists_finset_sup_basicOpen_eq hW hWV
  classical
  have hD (r : Γ(X, V)) : X.basicOpen (r ^ (n r + 1)) = X.basicOpen r :=
    X.basicOpen_pow r (n r).succ_pos
  refine ⟨t.image fun r ↦ r.val ^ (n r.val + 1), fun x hx ↦ ?_, fun r hr ↦ ?_⟩
  · rw [← ht, Finset.sup_eq_iSup] at hx
    obtain ⟨r, hx⟩ := Opens.mem_iSup.1 hx
    obtain ⟨hrt, hxr⟩ := Opens.mem_iSup.1 hx
    exact ⟨_, Finset.mem_image_of_mem _ hrt, (hD r.val).symm ▸ hxr⟩
  · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hr
    exact ⟨(hD r.val).trans_le r.property, hn r.val r.property⟩

/-- The affine case of `Scheme.Opens.isIso_ι_app_of_exists_isWeaklyRegular`: restriction of
functions from an affine open `V` to a quasi-compact open `W ⊆ V` is bijective if at every point
of `V` outside `W` the maximal ideal of the local ring contains a weakly regular sequence of
length two. -/
private theorem IsAffineOpen.presheaf_map_bijective_of_exists_isWeaklyRegular {V W : X.Opens}
    (hV : IsAffineOpen V) (hWV : W ≤ V) (hW : IsCompact (W : Set X))
    (h : ∀ x ∈ V, x ∉ W → ∃ a ∈ maximalIdeal (X.presheaf.stalk x),
      ∃ b ∈ maximalIdeal (X.presheaf.stalk x), IsWeaklyRegular (X.presheaf.stalk x) [a, b]) :
    Function.Bijective (X.presheaf.map (homOfLE hWV).op) := by
  have hinj : Function.Injective (X.presheaf.map (homOfLE hWV).op) :=
    Scheme.presheaf_map_injective_of_exists_isSMulRegular hWV fun x hx hxW ↦
      have ⟨a, ha, _, _, hab⟩ := h x hx hxW
      ⟨a, ha, ((isWeaklyRegular_cons_iff _ _ _).1 hab).1⟩
  refine ⟨hinj, fun s ↦ ?_⟩
  obtain ⟨F, hFW, hF⟩ := hV.exists_finset_mul_mem_range hWV hW s
  let := (X.presheaf.map (homOfLE hWV).op).hom.toAlgebra
  let f := Algebra.linearMap Γ(X, V) Γ(X, W)
  -- `I` is the ideal of the functions `r` on `V` such that `r s` extends to `V`
  let I : Ideal Γ(X, V) := (LinearMap.range f).colon {s}
  have hmem (r : Γ(X, V)) : r ∈ I ↔ ∃ c, X.presheaf.map (homOfLE hWV).op c =
      X.presheaf.map (homOfLE hWV).op r * s := Submodule.mem_colon_singleton
  by_contra hs
  have hI : I ≠ ⊤ := fun hI ↦ hs <| by simpa using (hmem 1).1 (hI ▸ Submodule.mem_top)
  -- a minimal prime `p` over `I` is a point `x` of `V`, which lies outside `W`
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes hI
  have hpp := hp.1.1
  obtain ⟨x, hx⟩ : ∃ x : V, hV.primeIdealOf x = ⟨p, hpp⟩ := hV.isoSpec.hom.surjective _
  have : IsLocalization.AtPrime (X.presheaf.stalk (x : X)) p := by
    have := hV.isLocalization_stalk x
    rwa [hx] at this
  have hxW : (x : X) ∉ W := fun hxW ↦ by
    obtain ⟨r, hrF, hxr⟩ := hFW x hxW
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk (x : X)) p r).2
      (hp.1.2 ((hmem r).2 (hF r hrF).2)) ((X.mem_basicOpen _ _ x.property).1 hxr)
  obtain ⟨a, ha, b, hb, hab⟩ := h x x.property hxW
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p,
    ← IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes _ p I hp] at ha hb
  -- a function on `W` killed by `F` vanishes, since each `r ∈ F` is invertible on `D(r)`
  have hzero (z : Γ(X, W)) (hz : ∀ r ∈ F, r • z = 0) : z = 0 := by
    refine X.IsSheaf.section_ext fun y hy ↦ ?_
    obtain ⟨r, hrF, hyr⟩ := hFW y hy
    have hrW := (hF r hrF).1
    refine ⟨X.basicOpen r, hrW, hyr, ?_⟩
    have hu : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le r)).op r) :=
      RingedSpace.isUnit_res_basicOpen _ r
    rw [← homOfLE_comp hrW hWV, op_comp, Functor.map_comp, CommRingCat.comp_apply] at hu
    have hz := congrArg (X.presheaf.map (homOfLE hrW).op) (hz r hrF)
    rw [Algebra.smul_def, map_mul, map_zero] at hz
    exact (hu.mul_right_eq_zero.1 hz).trans (map_zero _).symm
  -- so the regular pair provides a function outside `p` in `I`
  obtain ⟨w, hwp, hw⟩ := hab.exists_smul_mem_range_of_mem_radical_map_colon p.primeCompl
    (Algebra.linearMap Γ(X, V) (X.presheaf.stalk (x : X))) (f := f) hinj F
    (fun r hr ↦ (hF r hr).2) hzero ha hb
  exact hwp (hp.1.2 (Submodule.mem_colon_singleton.2 hw))

/-- **Hartogs extension of functions.** Let `U` be an open subscheme of `X` with quasi-compact
inclusion such that at every point outside `U` the maximal ideal of the local ring contains a
weakly regular sequence of length two. Then restriction of functions from any open `V` to `V ∩ U`
is an isomorphism. No Noetherian hypothesis is needed. -/
theorem Scheme.Opens.isIso_ι_app_of_exists_isWeaklyRegular (U : X.Opens) [QuasiCompact U.ι]
    (h : ∀ x ∉ U, ∃ a ∈ maximalIdeal (X.presheaf.stalk x),
      ∃ b ∈ maximalIdeal (X.presheaf.stalk x), IsWeaklyRegular (X.presheaf.stalk x) [a, b])
    (V : X.Opens) : IsIso (U.ι.app V) := by
  refine U.ι.isIso_app_of_isBasis (B := fun V : X.affineOpens ↦ V.val)
    X.isBasis_range_affineOpens (fun V ↦ ?_) V
  -- by `Scheme.Opens.ι_app`, `U.ι.app V` is the restriction from `V` to `V ∩ U`
  refine (ConcreteCategory.isIso_iff_bijective _).2
    (V.property.presheaf_map_bijective_of_exists_isWeaklyRegular (U.ι.image_preimage_le V) ?_
      fun x hxV hx ↦ h x fun hxU ↦ hx ⟨⟨x, hxU⟩, hxV, rfl⟩)
  rw [Scheme.Hom.coe_image]
  exact (U.ι.isCompact_preimage V.property.isCompact).image U.ι.continuous

/-- **Hartogs extension of global functions.** If the inclusion of an open `U` of `X` is
quasi-compact and at every point outside `U` the maximal ideal of the local ring contains a weakly
regular sequence of length two, then every function on `U` extends uniquely to `X`. -/
theorem Scheme.presheaf_map_leTop_bijective_of_exists_isWeaklyRegular (U : X.Opens)
    [QuasiCompact U.ι]
    (h : ∀ x ∉ U, ∃ a ∈ maximalIdeal (X.presheaf.stalk x),
      ∃ b ∈ maximalIdeal (X.presheaf.stalk x), IsWeaklyRegular (X.presheaf.stalk x) [a, b]) :
    Function.Bijective (X.presheaf.map U.leTop.op) := by
  -- `U.ι.app ⊤` is the restriction to the image of `U.ι`, which is `U`
  have key {W : X.Opens} (e : W = U) (hW : W ≤ ⊤)
      (hb : Function.Bijective (X.presheaf.map (homOfLE hW).op)) :
      Function.Bijective (X.presheaf.map U.leTop.op) := by
    subst e
    exact hb
  exact key U.ι_image_top (U.ι.image_preimage_le ⊤)
    ((ConcreteCategory.isIso_iff_bijective _).1 (U.isIso_ι_app_of_exists_isWeaklyRegular h ⊤))

/-- **Hartogs extension for affine targets.** Let `U` be an open subscheme of `X` with
quasi-compact inclusion such that at every point outside `U` the maximal ideal of the local ring
contains a weakly regular sequence of length two. If `q : Y ⟶ S` is affine and `p : X ⟶ S` is any
morphism, every morphism `g : U ⟶ Y` over `S` extends uniquely to a morphism `X ⟶ Y` over `S`. For
`p = 𝟙 X`, sections over `U` of an `X`-affine scheme extend uniquely to `X`. -/
theorem Scheme.Opens.existsUnique_ι_comp_eq_of_exists_isWeaklyRegular (U : X.Opens)
    [QuasiCompact U.ι]
    (h : ∀ x ∉ U, ∃ a ∈ maximalIdeal (X.presheaf.stalk x),
      ∃ b ∈ maximalIdeal (X.presheaf.stalk x), IsWeaklyRegular (X.presheaf.stalk x) [a, b])
    (p : X ⟶ S) (q : Y ⟶ S) [IsAffineHom q] (g : U.toScheme ⟶ Y) (hg : g ≫ q = U.ι ≫ p) :
    ∃! f : X ⟶ Y, f ≫ q = p ∧ U.ι ≫ f = g :=
  U.ι.existsUnique_comp_eq_of_isAffineHom p
    (fun _ ↦ U.isIso_ι_app_of_exists_isWeaklyRegular h _) q g hg.symm

end AlgebraicGeometry
