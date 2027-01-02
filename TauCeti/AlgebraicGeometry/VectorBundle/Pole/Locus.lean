/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Pole.Bound
import TauCeti.AlgebraicGeometry.IdealSheaf.IncidenceLocus
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
import TauCeti.AlgebraicGeometry.VectorBundle.MinorsIdeal

/-!
# Bounds on poles are closed conditions on the base

Let `π : X ⟶ S` be a morphism of schemes, for instance a relative curve, and let `φ : E|_U ⟶ F|_U`
be a morphism of vector bundles over an open `U` of `X`. Suppose that the poles of `φ` are bounded
by `I * J`, where `I` is an ideal sheaf and `J` is the ideal sheaf of a relative effective Cartier
divisor `D` which is finite and of finite presentation over `S`. If `π` is locally of finite
presentation, then so is `D` over `S`. This file proves that the stronger bound by `I` is a closed
condition on `S`: there is a closed subscheme `V(K)` of `S` such that, for every morphism
`t : S' ⟶ S`, the poles of the base change of `φ` are bounded by the inverse image of `I` if and
only if `t` factors through `V(K)`. Here the base change of `φ` is regarded over an open `W` of
`X ×_S S'` which lies over `U`, is scheme-theoretically dense and has quasi-compact inclusion. The
scheme `S'` is arbitrary, so this determines `V(K)` with its scheme structure whenever such `W`
exist for all `S'`.

The bound by `I * J` is given by a morphism `g : E ⊗ (I * J) ⟶ F` on `X`, and the bound by `I` holds
exactly when `g` vanishes on `D`
(`AlgebraicGeometry.Scheme.Modules.Hom.hasPolesBoundedBy_iff_pullback_map_eq_zero`). So `V(K)` is
the locus in `S` where `D` lies in the vanishing locus of `g`. It is closed because `D` is finite
locally free over `S` (`AlgebraicGeometry.Scheme.IdealSheafData.incidenceLocus`).

More generally, if the poles of `φ` are bounded by `I`, then the bound by `I` divided by `J`, which
also prescribes zeros along `D`, is a closed condition on `S`. The previous statement is the case of
the ideal sheaves `I * J` and `J`.

## Main declarations

* `HasPolesBoundedBy.exists_forall_hasPolesBoundedByDiv_pullback_iff`, in the namespace
  `AlgebraicGeometry.Scheme.Modules.Hom`: the closed condition for bounds by a difference of
  divisors, for morphisms from a quasi-coherent module to a finite locally free one;
* `AlgebraicGeometry.Scheme.Modules.Hom.exists_forall_hasPolesBoundedBy_pullback_iff`: the closed
  condition for morphisms from a quasi-coherent module to a finite locally free one;
* `exists_forall_hasPolesBoundedBy_pullbackOpenHom_iff` and
  `exists_forall_hasPolesBoundedByDiv_pullbackOpenHom_iff`, in the namespace
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf`: the closed conditions for morphisms of vector
  bundles over an open subscheme.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules.Hom

variable {X U S : Scheme.{u}} {j : U ⟶ X} {π : X ⟶ S} {I J : X.IdealSheafData} {M N : X.Modules}
  {φ : (pullback j).obj M ⟶ (pullback j).obj N}

/-- **Bounds by differences of divisors are closed conditions on the base.** Let the poles of
`φ : j^* M ⟶ j^* N` be bounded by `I`, where `M` is quasi-coherent, `N` is finite locally free, and
let `J` be an ideal sheaf such that `V(J)` is finite, flat and of finite presentation over `S`, for
instance the ideal sheaf of a relative effective Cartier divisor with these finiteness conditions.
Then there is an ideal sheaf `K` on `S` such that, for every
base change `X'` of `X` along a morphism `t : S' ⟶ S` and every quasi-compact and
scheme-theoretically dominant `j' : U' ⟶ X'` over `j`, the poles of the pullback of `φ` to `U'` are
bounded by the inverse image of `I` divided by that of `J` if and only if `t` factors through
`V(K)`. -/
theorem HasPolesBoundedBy.exists_forall_hasPolesBoundedByDiv_pullback_iff [M.IsQuasicoherent]
    (hφ : φ.HasPolesBoundedBy I) (hN : isFiniteLocallyFree X N)
    [Flat (J.subschemeι ≫ π)] [IsFinite (J.subschemeι ≫ π)]
    [LocallyOfFinitePresentation (J.subschemeι ≫ π)] :
    ∃ K : S.IdealSheafData, ∀ {S' X' U' : Scheme.{u}} {t : S' ⟶ S} {g : X' ⟶ X} {π' : X' ⟶ S'}
      {j' : U' ⟶ X'} {g' : U' ⟶ U} (_ : IsPullback g π' π t) (sq : CommSq g' j' j g)
      [QuasiCompact j'] [IsSchemeTheoreticallyDominant j'],
      ((pullbackCompIsoOfCommSq sq).inv.app M ≫
        (pullback g').map φ ≫ (pullbackCompIsoOfCommSq sq).hom.app N).HasPolesBoundedByDiv
          (I.comap g) (J.comap g) ↔ K ≤ t.ker := by
  obtain ⟨a, ha⟩ := hasPolesBoundedBy_iff.mp hφ
  refine ⟨IdealSheafData.incidenceLocus π (a.minorsIdeal hN 1) J, fun {S' X' U' t g π' j' g'}
    H sq _ _ ↦ ?_⟩
  have hN' := isFiniteLocallyFree_pullback g hN
  have := hN'.1
  have := hN'.2
  have := j'.mono_pullbackPushforwardAdjunction_unit hN'
  -- The base change `a'` of `a` exhibits the bound of the pullback of `φ` by the pulled back ideal.
  obtain ⟨q, a', _, hq, ha'⟩ := exists_epi_comp_eq_pullback_map ha sq
  -- The locus is where the pullback of `a`, or equivalently `a'`, vanishes on the inverse image
  -- of `V(J)`.
  have hK := minorsIdeal_one_le_ker_iff ((pullback g).map a) hN' (J.comap g).subschemeι
  rw [IdealSheafData.ker_subschemeι, minorsIdeal_pullback a hN, ← hq, Functor.map_comp] at hK
  rw [hasPolesBoundedByDiv_iff_pullback_map_eq_zero ha',
    IdealSheafData.incidenceLocus_le_ker_iff_of_isPullback _ _ H, hK,
    ← cancel_epi ((pullback (J.comap g).subschemeι).map q), comp_zero]

/-- **Bounds on poles are closed conditions on the base.** Let the poles of `φ : j^* M ⟶ j^* N` be
bounded by `I * J`, where `M` is quasi-coherent, `N` is finite locally free, and `J` is the ideal
sheaf of a relative effective Cartier divisor on `X` over `S` which is finite and of finite
presentation over `S`. Then there is an ideal sheaf `K` on `S` such that, for every base change `X'`
of `X` along a morphism `t : S' ⟶ S` and every flat, quasi-compact and scheme-theoretically dominant
`j' : U' ⟶ X'` over `j`, the poles of the pullback of `φ` to `U'` are bounded by the inverse image
of `I` if and only if `t` factors through `V(K)`. -/
theorem exists_forall_hasPolesBoundedBy_pullback_iff [M.IsQuasicoherent]
    (hN : isFiniteLocallyFree X N) (hJ : J.IsRelativeEffectiveCartier π)
    [IsFinite (J.subschemeι ≫ π)] [LocallyOfFinitePresentation (J.subschemeι ≫ π)]
    (hφ : φ.HasPolesBoundedBy (I * J)) :
    ∃ K : S.IdealSheafData, ∀ {S' X' U' : Scheme.{u}} {t : S' ⟶ S} {g : X' ⟶ X} {π' : X' ⟶ S'}
      {j' : U' ⟶ X'} {g' : U' ⟶ U} (_ : IsPullback g π' π t) (sq : CommSq g' j' j g)
      [Flat j'] [QuasiCompact j'] [IsSchemeTheoreticallyDominant j'],
      ((pullbackCompIsoOfCommSq sq).inv.app M ≫
        (pullback g').map φ ≫ (pullbackCompIsoOfCommSq sq).hom.app N).HasPolesBoundedBy
          (I.comap g) ↔ K ≤ t.ker := by
  have := hJ.flat
  obtain ⟨K, hK⟩ := hφ.exists_forall_hasPolesBoundedByDiv_pullback_iff (J := J) (π := π) hN
  refine ⟨K, fun {S' X' U' t g π' j' g'} H sq _ _ _ ↦ ?_⟩
  have hN' := isFiniteLocallyFree_pullback g hN
  have := hN'.1
  have := hN'.2
  -- A bound by `I` is a bound by `I * J` divided by `J`.
  rw [← hK H sq, IdealSheafData.comap_mul, ← hasPolesBoundedByDiv_top_right_iff,
    ← hasPolesBoundedByDiv_mul_right_iff (hJ.comap_of_isPullback H).isEffectiveCartier,
    ← IdealSheafData.one_eq_top, one_mul]

end AlgebraicGeometry.Scheme.Modules.Hom

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry Scheme.Modules Scheme.Modules.Hom

variable {X S : Scheme.{u}} {E F : FiniteLocallyFreeSheaf X} {U : X.Opens} {π : X ⟶ S}
  {I J : X.IdealSheafData} {φ : (pullback U.ι).obj E ⟶ (pullback U.ι).obj F}

/-- **Bounds by differences of divisors are closed conditions on the base**, for a morphism
`φ : E|_U ⟶ F|_U` of vector bundles whose poles are bounded by `I * L`. Here `J * L` is the ideal
sheaf of a relative effective Cartier divisor on `X` over `S` which is finite and of finite
presentation over `S`, and `I` is any ideal sheaf. There is an ideal sheaf `K` on `S` such that, for
every base change `X'` of `X` along a morphism `t : S' ⟶ S` and every scheme-theoretically dense
open `W` of `X'` over `U` with quasi-compact inclusion, the poles of the pullback of `φ` to `W` are
bounded by the inverse image of `I` divided by that of `J` if and only if `t` factors through
`V(K)`. -/
theorem exists_forall_hasPolesBoundedByDiv_pullbackOpenHom_iff {L : X.IdealSheafData}
    (hJL : (J * L).IsRelativeEffectiveCartier π)
    [IsFinite ((J * L).subschemeι ≫ π)] [LocallyOfFinitePresentation ((J * L).subschemeι ≫ π)]
    (hφ : (toModuleHom φ).HasPolesBoundedBy (I * L)) :
    ∃ K : S.IdealSheafData, ∀ {S' X' : Scheme.{u}} {t : S' ⟶ S} {g : X' ⟶ X} {π' : X' ⟶ S'}
      (_ : IsPullback g π' π t) {W : X'.Opens} (hW : W ≤ g ⁻¹ᵁ U)
      [QuasiCompact W.ι] [IsSchemeTheoreticallyDominant W.ι],
      (toModuleHom (Scheme.Hom.pullbackOpenHom g hW φ)).HasPolesBoundedByDiv
        (I.comap g) (J.comap g) ↔ K ≤ t.ker := by
  have := hJL.flat
  obtain ⟨K, hK⟩ := hφ.exists_forall_hasPolesBoundedByDiv_pullback_iff (J := J * L) (π := π)
    F.property
  refine ⟨K, fun {_ _ _ g _} H W hW _ _ ↦ ?_⟩
  have hL : (L.comap g).IsEffectiveCartier := by
    have h := (hJL.comap_of_isPullback H).isEffectiveCartier
    rw [Scheme.IdealSheafData.comap_mul] at h
    exact h.of_mul_right
  rw [← hasPolesBoundedByDiv_mul_right_iff hL, ← Scheme.IdealSheafData.comap_mul,
    ← Scheme.IdealSheafData.comap_mul,
    ← hK H ⟨Scheme.Hom.resLE_comp_ι _ hW⟩,
    Scheme.Hom.toModuleHom_pullbackOpenHom, hasPolesBoundedByDiv_map_comp_iff, ← Category.assoc,
    ← Category.assoc, hasPolesBoundedByDiv_comp_map_iff, Category.assoc]

/-- **Bounds on poles are closed conditions on the base**, for a morphism `φ : E|_U ⟶ F|_U` of
vector bundles whose poles are bounded by `I * J`. Here `J` is the ideal sheaf of a relative
effective Cartier divisor on `X` over `S` which is finite and of finite presentation over `S`, and
`I` is any ideal sheaf. There is an ideal sheaf `K` on `S` such that, for every base change `X'` of
`X` along a morphism `t : S' ⟶ S` and every scheme-theoretically dense open `W` of `X'` over `U`
with quasi-compact inclusion, the poles of the pullback of `φ` to `W` are bounded by the inverse
image of `I` if and only if `t` factors through `V(K)`. -/
theorem exists_forall_hasPolesBoundedBy_pullbackOpenHom_iff
    (hJ : J.IsRelativeEffectiveCartier π) [IsFinite (J.subschemeι ≫ π)]
    [LocallyOfFinitePresentation (J.subschemeι ≫ π)]
    (hφ : (toModuleHom φ).HasPolesBoundedBy (I * J)) :
    ∃ K : S.IdealSheafData, ∀ {S' X' : Scheme.{u}} {t : S' ⟶ S} {g : X' ⟶ X} {π' : X' ⟶ S'}
      (_ : IsPullback g π' π t) {W : X'.Opens} (hW : W ≤ g ⁻¹ᵁ U)
      [QuasiCompact W.ι] [IsSchemeTheoreticallyDominant W.ι],
      (toModuleHom (Scheme.Hom.pullbackOpenHom g hW φ)).HasPolesBoundedBy (I.comap g) ↔
        K ≤ t.ker := by
  -- This is the bound by `I` divided by `⊤`, with `⊤ * J = J`.
  have h : ⊤ * J = J := by rw [← Scheme.IdealSheafData.one_eq_top, one_mul]
  have : IsFinite ((⊤ * J).subschemeι ≫ π) := by rwa [h]
  have : LocallyOfFinitePresentation ((⊤ * J).subschemeι ≫ π) := by rwa [h]
  simpa only [Scheme.IdealSheafData.comap_top, hasPolesBoundedByDiv_top_right_iff] using
    exists_forall_hasPolesBoundedByDiv_pullbackOpenHom_iff (J := ⊤) (by rwa [h]) hφ

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
