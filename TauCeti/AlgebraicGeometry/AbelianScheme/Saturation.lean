/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Divisibility
public import TauCeti.AlgebraicGeometry.AbelianScheme.Etale
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Pullback
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Saturation of homomorphisms of abelian schemes under specialization

Let `A` and `B` be abelian schemes over a connected scheme `S`, with `A` commutative, and let `n`
be an integer invertible on `S`. For a morphism `p : T ⟶ S` from a nonempty scheme, such as a
geometric point of `S`, restriction of homomorphisms `Hom_S(A, B) ⟶ Hom_T(A_T, B_T)` has cokernel
without `n`-torsion: if `ψ : A ⟶ B` restricts to `n` times a homomorphism `φ : A_T ⟶ B_T`, then
`ψ` is `n` times a unique homomorphism `χ : A ⟶ B`, and `χ` restricts to `φ`
(`TauCeti.AlgebraicGeometry.AbelianScheme.existsUnique_comp_mulBy_eq_and_baseChange_eq`).

The key step is `TauCeti.AlgebraicGeometry.AbelianScheme.comp_eq_one_of_baseChange`: a
homomorphism which kills the `n`-torsion of `A_T` already kills the `n`-torsion of `A`. The
scheme-theoretic torsion `A[n]` and `B[n]` are finite étale over `S` because `n` is invertible
(`TauCeti.AlgebraicGeometry.AbelianScheme.etale_pullback_snd_mulBy_left_zeroSection`), so the
restriction of `ψ` to `A[n] ⟶ B[n]` and the zero map are morphisms of finite étale schemes over
`S`. They agree after base change to `T`, hence everywhere, since base change of finite étale
schemes to a nonempty scheme over a connected base is faithful
(`TauCeti.FiniteEtaleScheme.faithful_pullback_of_preconnectedSpace`). Torsion then detects
divisibility of `ψ`
(`TauCeti.AlgebraicGeometry.AbelianScheme.existsUnique_comp_mulBy_eq_iff_of_isUnit`), and `χ`
restricts to `φ` because homomorphisms over `T` have no `n`-torsion either.

Over a base where every nonzero integer is invertible, for instance a scheme over `ℚ`, the
cokernel of restriction is therefore torsion-free. Invertibility of `n` is used through the
étaleness of `A[n]` and `B[n]`: in residue characteristic `p`, multiplication by `p` on a
positive-dimensional fibre is not étale, so `A[p]` is not finite étale over `S`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.comp_eq_one_of_baseChange`: a homomorphism whose
  restriction to `T` kills the `n`-torsion kills the `n`-torsion.
* `TauCeti.AlgebraicGeometry.AbelianScheme.existsUnique_comp_mulBy_eq_and_baseChange_eq`: a
  homomorphism whose restriction to `T` is `n` times a homomorphism `φ` is `n` times a unique
  homomorphism, which restricts to `φ`.

## References

* J. S. Milne, *Abelian Varieties*, version 2.0 (2008), Remark 8.12, for the factorization
  through multiplication by `n` of a homomorphism vanishing on the `n`-torsion.
-/

public section

open CategoryTheory Limits MonObj
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {S T : Scheme.{u}} {A B : AbelianScheme S} {n : ℤ}

/-- The scheme-theoretic `n`-torsion `A[n]`, the fibre product of `[n]` with the zero section, in
the form in which `etale_pullback_snd_mulBy_left_zeroSection` states its étaleness. -/
private noncomputable abbrev torsionScheme (A : AbelianScheme S) (n : ℤ) : Scheme.{u} :=
  pullback (A.mulBy n).left A.zeroSection

/-- The restriction of a homomorphism `ψ : A ⟶ B` to `A[n] ⟶ B[n]`. -/
private noncomputable def torsionMap (ψ : A ⟶ B) : torsionScheme A n ⟶ torsionScheme B n :=
  pullback.map _ _ _ _ (toOverHom ψ).left (𝟙 S) (toOverHom ψ).left
    (by rw [← Over.comp_left, ← Over.comp_left, mulBy_comp]) (by
      rw [Category.id_comp]
      exact zeroSection_comp ψ)

/-- The zero map `A[n] ⟶ B[n]`. -/
private noncomputable def torsionOne (A B : AbelianScheme S) (n : ℤ) :
    torsionScheme A n ⟶ torsionScheme B n :=
  pullback.lift (pullback.snd _ _ ≫ B.zeroSection) (pullback.snd _ _) (by
    rw [Category.assoc, zeroSection_comp_mulBy_left])

/-- A homomorphism kills a point of `A` with values in `X` whose `n`-th power is the unit, once it
kills the inclusion of `A[n]`. -/
private lemma comp_eq_one_of_torsion (ψ : A ⟶ B)
    (hψ : pullback.fst (A.mulBy n).left A.zeroSection ≫ (toOverHom ψ).left =
      pullback.snd _ _ ≫ B.zeroSection)
    {X : Over S} (x : X ⟶ A.toOver) (hx : x ^ n = 1) : x ≫ toOverHom ψ = 1 := by
  have hx' : x.left ≫ (A.mulBy n).left = X.hom ≫ A.zeroSection := by
    rw [← Over.comp_left, comp_mulBy, hx, Over.Hom.one_left]
  ext1
  rw [Over.comp_left, Over.Hom.one_left, ← pullback.lift_fst _ _ hx', Category.assoc, hψ,
    pullback.lift_snd_assoc]

/-- A point of `A` which factors through `A[n]` has `n`-th power the unit. -/
private lemma zpow_eq_one_of_lift {X : Over S} (x : X ⟶ A.toOver)
    (z : X.left ⟶ torsionScheme A n) (hz : z ≫ pullback.fst _ _ = x.left) : x ^ n = 1 := by
  have hzq : z ≫ pullback.snd (A.mulBy n).left A.zeroSection = X.hom := by
    rw [← Over.w x, ← hz, Category.assoc, ← Over.w (A.mulBy n), pullback.condition_assoc,
      zeroSection_comp_toOver_hom, Category.comp_id]
  rw [← comp_mulBy]
  ext1
  rw [Over.comp_left, Over.Hom.one_left, ← hz, Category.assoc, pullback.condition,
    ← Category.assoc, hzq]

/-- The scheme-theoretic `n`-torsion `A[n]` as a finite étale scheme over `S`, when `n` is
invertible on `S`. -/
private noncomputable def torsionFiniteEtale (A : AbelianScheme S) (hn : IsUnit (n : Γ(S, ⊤))) :
    FiniteEtaleScheme S :=
  have hA (s : S) : (n : S.residueField s) ≠ 0 ∨ A.relativeDimension s = 0 :=
    .inl (S.intCast_residueField_ne_zero_of_isUnit hn s)
  have := etale_pullback_snd_mulBy_left_zeroSection hA
  have := isFinite_pullback_snd_mulBy_left_zeroSection hA
  FiniteEtaleScheme.ofHom (pullback.snd (A.mulBy n).left A.zeroSection)

/-- Over a connected base on which `n` is invertible, the restriction `A[n] ⟶ B[n]` of a
homomorphism `ψ` is zero once it is zero after base change along a morphism `p : T ⟶ S` from a
nonempty scheme: `A[n]` and `B[n]` are finite étale, and base change of finite étale schemes to
`T` is faithful. -/
private lemma torsionMap_eq_torsionOne [PreconnectedSpace S] (hn : IsUnit (n : Γ(S, ⊤)))
    (p : T ⟶ S) [Nonempty T] (ψ : A ⟶ B)
    (h : pullback.fst (pullback.snd (A.mulBy n).left A.zeroSection) p ≫ torsionMap ψ =
      pullback.fst _ p ≫ torsionOne A B n) :
    torsionMap ψ = torsionOne A B n := by
  -- By definition (`FiniteEtaleScheme.ofHom_obj`) the objects of `EA` and `EB` are
  -- `Over.mk (pullback.snd _ _)`, so `EA.obj.hom` is `pullback.snd (A.mulBy n).left A.zeroSection`:
  -- the `Over.homMk` constructions below and the two closing `exact`s use this unfolding.
  let EA := torsionFiniteEtale A hn
  let EB := torsionFiniteEtale B hn
  let a : EA ⟶ EB := ObjectProperty.homMk
    (Over.homMk (torsionMap ψ) (pullback.lift_snd _ _ _ |>.trans (Category.comp_id _)))
  let b : EA ⟶ EB := ObjectProperty.homMk (Over.homMk (torsionOne A B n) (pullback.lift_snd _ _ _))
  have hab : a = b := by
    refine (FiniteEtaleScheme.pullback p).map_injective (ObjectProperty.hom_ext _ ?_)
    rw [FiniteEtaleScheme.pullback_map_hom, FiniteEtaleScheme.pullback_map_hom]
    ext1
    simp only [Over.pullback_map_left]
    refine pullback.hom_ext ?_ (by rw [pullback.lift_snd, pullback.lift_snd])
    rw [pullback.lift_fst, pullback.lift_fst]
    exact h
  -- `(ObjectProperty.homMk (Over.homMk f _)).hom.left` is `f` (`ObjectProperty.homMk_hom`,
  -- `Over.homMk_left`); `simp` cannot use these here, since the source of `Over.homMk f _` is
  -- `EA.obj` rather than syntactically `Over.mk (pullback.snd _ _)`.
  exact congrArg (fun k ↦ k.hom.left) hab

/-- **Killing torsion descends from one point of a connected base.** Let `S` be connected, `n` be
invertible on `S`, and `p : T ⟶ S` be a morphism from a nonempty scheme. If the base change to `T`
of a homomorphism `ψ : A ⟶ B` kills every point `y` of `A_T` with `y ^ n = 1`, then `ψ` kills every
point `x` of `A` with `x ^ n = 1`. -/
theorem comp_eq_one_of_baseChange [PreconnectedSpace S] (hn : IsUnit (n : Γ(S, ⊤)))
    (p : T ⟶ S) [Nonempty T] (ψ : A ⟶ B)
    (hψ : ∀ (X : Over T) (y : X ⟶ (A.baseChange p).toOver), y ^ n = 1 →
      y ≫ toOverHom ((baseChangeFunctor p).map ψ) = 1)
    {X : Over S} (x : X ⟶ A.toOver) (hx : x ^ n = 1) : x ≫ toOverHom ψ = 1 := by
  let q := pullback.snd (A.mulBy n).left A.zeroSection
  -- points of `A_T` with values in `Y` are points of `A` with values in `Y` viewed over `S`
  have hψ' (Y : Over T) (x : (Over.map p).obj Y ⟶ A.toOver) (hx : x ^ n = 1) :
      x ≫ toOverHom ψ = 1 := by
    let eA := GroupScheme.baseChangePointMulEquiv p (Grp.mk A.toOver) Y
    have h := GroupScheme.baseChangePointMulEquiv_naturality_right p
      (G := Grp.mk A.toOver) (H := Grp.mk B.toOver) (toGrpFunctor.map ψ) Y (eA.symm x)
    rw [MulEquiv.apply_symm_apply, toGrpFunctor_map_hom_hom] at h
    -- `(Over.pullback p).mapGrp.map (toGrpFunctor.map ψ)` is `toGrpFunctor.map` of the base change
    -- of `ψ` (`toGrpFunctor_map_baseChangeFunctor_map`), between group objects which are by
    -- definition those of `A.baseChange p` and `B.baseChange p` (`grpMk_baseChange_toOver`), so
    -- the point groups agree and `hψ` applies to `eA.symm x`. Rewriting is blocked by the
    -- dependent types of the point equivalences, so we `change`.
    change (GroupScheme.baseChangePointMulEquiv p (Grp.mk B.toOver) Y)
      (eA.symm x ≫ toOverHom ((baseChangeFunctor p).map ψ)) = x ≫ toOverHom ψ at h
    rw [← h, MulEquiv.map_eq_one_iff]
    exact hψ Y _ ((map_zpow _ x n).symm.trans ((congrArg _ hx).trans (map_one _)))
  -- over `T`, the restriction of `ψ` to `A[n]` is zero
  have hT : pullback.fst q p ≫ pullback.fst _ _ ≫ (toOverHom ψ).left =
      pullback.fst q p ≫ q ≫ B.zeroSection := by
    let W : Over T := Over.mk (pullback.snd q p)
    have hW : (pullback.fst q p ≫ pullback.fst _ _) ≫ A.toOver.hom = ((Over.map p).obj W).hom := by
      rw [Category.assoc, ← Over.w (A.mulBy n), pullback.condition_assoc,
        zeroSection_comp_toOver_hom, Category.comp_id, Over.map_obj_hom]
      exact pullback.condition
    let x : (Over.map p).obj W ⟶ A.toOver := Over.homMk _ hW
    have h := congrArg Over.Hom.left
      (hψ' W x (zpow_eq_one_of_lift x (pullback.fst q p) (Over.homMk_left _ _).symm))
    simp only [x, W, Over.comp_left, Over.Hom.one_left, Over.map_obj_hom, Over.homMk_left,
      Over.mk_hom] at h
    simpa only [Category.assoc, pullback.condition_assoc] using h
  -- hence it is zero everywhere, since `S` is connected
  have hq := torsionMap_eq_torsionOne hn p ψ (by
    rw [← cancel_mono (pullback.fst (B.mulBy n).left B.zeroSection), Category.assoc,
      Category.assoc, torsionMap, torsionOne, pullback.lift_fst, pullback.lift_fst]
    exact hT)
  refine comp_eq_one_of_torsion ψ ?_ x hx
  have := congrArg (· ≫ pullback.fst (B.mulBy n).left B.zeroSection) hq
  simpa only [torsionMap, torsionOne, pullback.lift_fst] using this

variable [IsCommMonObj A.toOver]

/-- **Saturation of homomorphisms under specialization.** Let `S` be connected, `n` be invertible
on `S`, and `p : T ⟶ S` be a morphism from a nonempty scheme, such as a geometric point of `S`. If
the base change to `T` of a homomorphism `ψ : A ⟶ B` is `n` times a homomorphism `φ`, then `ψ` is
`n` times a unique homomorphism `χ`, and the base change of `χ` is `φ`. Thus restriction of
homomorphisms to `T` has cokernel without `n`-torsion. -/
theorem existsUnique_comp_mulBy_eq_and_baseChange_eq [PreconnectedSpace S]
    (hn : IsUnit (n : Γ(S, ⊤))) (p : T ⟶ S) [Nonempty T] (ψ : A ⟶ B)
    (φ : A.baseChange p ⟶ B.baseChange p)
    (hφ : toOverHom φ ≫ (B.baseChange p).mulBy n = toOverHom ((baseChangeFunctor p).map ψ)) :
    ∃! χ : A ⟶ B, toOverHom χ ≫ B.mulBy n = toOverHom ψ ∧ (baseChangeFunctor p).map χ = φ := by
  -- `ψ` kills the `n`-torsion of `A`, since its base change `n • φ` kills that of `A_T`
  obtain ⟨χ, hχ, huniq⟩ := (existsUnique_comp_mulBy_eq_iff_of_isUnit hn ψ).mpr fun X x hx ↦
    comp_eq_one_of_baseChange hn p ψ (fun Y y hy ↦ by
      -- the unit of `(baseChangeFunctor p).obj B`, which is `B.baseChange p`
      change _ = (1 : Y ⟶ (B.baseChange p).toOver)
      refine (congrArg (y ≫ ·) hφ).symm.trans ?_
      rw [← mulBy_comp, ← Category.assoc, comp_mulBy, hy, MonObj.one_comp]) x hx
  refine ⟨χ, ⟨hχ, ?_⟩, fun χ' hχ' ↦ huniq χ' hχ'.1⟩
  have hnT : IsUnit (n : Γ(T, ⊤)) := by
    rw [← map_intCast p.appTop.hom]
    exact hn.map _
  let χT : A.baseChange p ⟶ B.baseChange p := (baseChangeFunctor p).map χ
  -- the base change of `χ` is `φ` up to `n`-torsion, which homomorphisms over `T` do not have
  have h : toOverHom χT ≫ (B.baseChange p).mulBy n = toOverHom φ ≫ (B.baseChange p).mulBy n := by
    rw [toOverHom_baseChangeFunctor_map] at hφ
    rw [hφ, ← pullback_map_mulBy, ← hχ, Functor.map_comp]
    exact congrArg (· ≫ _) (toOverHom_baseChangeFunctor_map p χ)
  rw [comp_mulBy, comp_mulBy] at h
  exact toOverHom_injective
    ((zpow_left_inj_of_isUnit (h := toOverHom χT) (h' := toOverHom φ) hnT).mp h)

end TauCeti.AlgebraicGeometry.AbelianScheme
