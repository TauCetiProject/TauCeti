/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Divisibility
public import TauCeti.AlgebraicGeometry.AbelianScheme.Etale
public import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified
import TauCeti.AlgebraicGeometry.GroupScheme.CentralIsogeny.BaseChange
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
restriction of `ψ` to `A[n] ⟶ B[n]` and the zero map are morphisms out of a universally open and
closed scheme into an unramified separated one. They agree after base change to `T`, hence
everywhere, since `S` is connected (`AlgebraicGeometry.ext_of_pullback_fst_comp_eq`). Torsion then
detects divisibility of `ψ`
(`TauCeti.AlgebraicGeometry.AbelianScheme.existsUnique_comp_mulBy_eq_iff_of_isUnit`), and `χ`
restricts to `φ` because homomorphisms over `T` have no `n`-torsion either.

Over a base where every nonzero integer is invertible, for instance a scheme over `ℚ`, the
cokernel of restriction is therefore torsion-free. Invertibility of `n` is used through the
étaleness of `A[n]` and `B[n]`: in residue characteristic `p`, multiplication by `p` on a
positive-dimensional fibre is not étale, and the locus where two maps out of `A[p]` agree need not
be open.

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

/-- **Killing torsion descends from one point of a connected base.** Let `S` be connected, `n` be
invertible on `S`, and `p : T ⟶ S` be a morphism from a nonempty scheme. If the base change to `T`
of a homomorphism `ψ : A ⟶ B` kills every point `y` of `A_T` with `y ^ n = 1`, then `ψ` kills every
point `x` of `A` with `x ^ n = 1`. -/
theorem comp_eq_one_of_baseChange [ConnectedSpace S] (hn : IsUnit (n : Γ(S, ⊤)))
    (p : T ⟶ S) [Nonempty T] (ψ : A ⟶ B)
    (hψ : ∀ (X : Over T) (y : X ⟶ (A.baseChange p).toOver), y ^ n = 1 →
      y ≫ toOverHom ((baseChangeFunctor p).map ψ) = 1)
    {X : Over S} (x : X ⟶ A.toOver) (hx : x ^ n = 1) : x ≫ toOverHom ψ = 1 := by
  have hres (s : S) : (n : S.residueField s) ≠ 0 ∨ B.relativeDimension s = 0 :=
    .inl (S.intCast_residueField_ne_zero_of_isUnit hn s)
  have hres' (s : S) : (n : S.residueField s) ≠ 0 ∨ A.relativeDimension s = 0 :=
    .inl (S.intCast_residueField_ne_zero_of_isUnit hn s)
  have := etale_pullback_snd_mulBy_left_zeroSection hres
  have := isFinite_pullback_snd_mulBy_left_zeroSection hres
  have := etale_pullback_snd_mulBy_left_zeroSection hres'
  have := isFinite_pullback_snd_mulBy_left_zeroSection hres'
  let q := pullback.snd (A.mulBy n).left A.zeroSection
  -- points of `A_T` with values in `Y` are points of `A` with values in `Y` viewed over `S`
  have hψ' (Y : Over T) (x : (Over.map p).obj Y ⟶ A.toOver) (hx : x ^ n = 1) :
      x ≫ toOverHom ψ = 1 := by
    let eA := GroupScheme.baseChangePointMulEquiv p (Grp.mk A.toOver) Y
    let eB := GroupScheme.baseChangePointMulEquiv p (Grp.mk B.toOver) Y
    have hn' : eA.symm x ^ n = 1 := (map_zpow eA.symm x n).symm.trans
      ((congrArg eA.symm hx).trans (map_one _))
    have h := (congrArg eB (hψ Y (eA.symm x) hn')).trans (map_one eB)
    refine Eq.trans ?_ h
    have := GroupScheme.baseChangePointMulEquiv_pointMap p (toGrpFunctor.map ψ) Y (eA.symm x)
    simp only [GroupScheme.pointMap_apply] at this
    -- `this` is stated for `toGrpFunctor`, which is definitionally `Grp.mk` and `toOverHom`
    exact (congrArg (· ≫ toOverHom ψ) (eA.apply_symm_apply x)).symm.trans
      (this.symm.trans (congrArg eB (GroupScheme.pointMap_apply _ _ _)))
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
    rw [Over.comp_left, Over.Hom.one_left, Over.map_obj_hom] at h
    exact (Category.assoc _ _ _).symm.trans (h.trans ((Category.assoc _ _ _).trans
      (pullback.condition_assoc (f := q) (g := p) _).symm))
  -- hence it is zero everywhere, since `S` is connected
  have hq : torsionMap (n := n) ψ = torsionOne A B n := by
    refine ext_of_pullback_fst_comp_eq (q := q) (pullback.snd _ _) ?_ ?_ p ?_
    · exact pullback.lift_snd _ _ _ |>.trans (Category.comp_id _)
    · exact pullback.lift_snd _ _ _
    · rw [← cancel_mono (pullback.fst (B.mulBy n).left B.zeroSection), Category.assoc,
        Category.assoc, torsionMap, torsionOne, pullback.lift_fst, pullback.lift_fst]
      exact hT
  refine comp_eq_one_of_torsion ψ ?_ x hx
  have := congrArg (· ≫ pullback.fst (B.mulBy n).left B.zeroSection) hq
  simpa only [torsionMap, torsionOne, pullback.lift_fst] using this

variable [IsCommMonObj A.toOver]

/-- **Saturation of homomorphisms under specialization.** Let `S` be connected, `n` be invertible
on `S`, and `p : T ⟶ S` be a morphism from a nonempty scheme, such as a geometric point of `S`. If
the base change to `T` of a homomorphism `ψ : A ⟶ B` is `n` times a homomorphism `φ`, then `ψ` is
`n` times a unique homomorphism `χ`, and the base change of `χ` is `φ`. Thus restriction of
homomorphisms to `T` has cokernel without `n`-torsion. -/
theorem existsUnique_comp_mulBy_eq_and_baseChange_eq [ConnectedSpace S]
    (hn : IsUnit (n : Γ(S, ⊤))) (p : T ⟶ S) [Nonempty T] (ψ : A ⟶ B)
    (φ : A.baseChange p ⟶ B.baseChange p)
    (hφ : toOverHom φ ≫ (B.baseChange p).mulBy n = toOverHom ((baseChangeFunctor p).map ψ)) :
    ∃! χ : A ⟶ B, toOverHom χ ≫ B.mulBy n = toOverHom ψ ∧ (baseChangeFunctor p).map χ = φ := by
  -- `ψ` kills the `n`-torsion of `A`, since its base change `n • φ` kills that of `A_T`
  obtain ⟨χ, hχ, huniq⟩ := (existsUnique_comp_mulBy_eq_iff_of_isUnit hn ψ).mpr fun X x hx ↦
    comp_eq_one_of_baseChange hn p ψ (fun Y y hy ↦ by
      refine (congrArg (y ≫ ·) hφ).symm.trans ?_
      rw [← mulBy_comp, ← Category.assoc, comp_mulBy, hy, MonObj.one_comp]
      -- the two units are those of `A.baseChange p` and of its definitional unfolding
      rfl) x hx
  refine ⟨χ, ⟨hχ, ?_⟩, fun χ' hχ' ↦ huniq χ' hχ'.1⟩
  have hnT : IsUnit (n : Γ(T, ⊤)) := by
    rw [← map_intCast p.appTop.hom]
    exact hn.map _
  let χT : A.baseChange p ⟶ B.baseChange p := (baseChangeFunctor p).map χ
  -- the base change of `χ` is `φ` up to `n`-torsion, which homomorphisms over `T` do not have
  have h : toOverHom χT ≫ (B.baseChange p).mulBy n = toOverHom φ ≫ (B.baseChange p).mulBy n :=
    ((congrArg ((Over.pullback p).map (toOverHom χ) ≫ ·) (pullback_map_mulBy B p n)).symm.trans
      (((Over.pullback p).map_comp _ _).symm.trans (congrArg _ hχ))).trans hφ.symm
  rw [comp_mulBy, comp_mulBy] at h
  exact toOverHom_injective
    ((zpow_left_inj_of_isUnit (h := toOverHom χT) (h' := toOverHom φ) hnT).mp h)

end TauCeti.AlgebraicGeometry.AbelianScheme
