/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Divisibility
public import TauCeti.AlgebraicGeometry.AbelianScheme.Etale
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Pullback.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Point
import TauCeti.AlgebraicGeometry.ResidueField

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
scheme-theoretic torsion `A[n]` and `B[n]`, the sources of the universal torsion points
`TauCeti.GroupScheme.torsionPoint`, are finite étale over `S` because `n` is invertible
(`TauCeti.AlgebraicGeometry.AbelianScheme.etale_pullback_snd_mulBy_left_zeroSection`), so the
restriction of `ψ` to `A[n] ⟶ B[n]` and the zero map are morphisms of finite étale schemes over
`S`. They agree after base change to `T`, hence everywhere, since base change of finite étale
schemes to a nonempty scheme over a connected base is faithful
(`TauCeti.FiniteEtaleScheme.faithful_pullback_of_preconnectedSpace`). Torsion then detects
divisibility of `ψ`
(`TauCeti.AlgebraicGeometry.AbelianScheme.existsUnique_comp_mulBy_eq_iff_of_ne_zero`), and `χ`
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

/-- The scheme-theoretic `n`-torsion `A[n]`, the source of `GroupScheme.torsionPoint A.toOver n`,
as a finite étale scheme over `S`, when `n` is invertible on `S`. -/
private noncomputable def torsionFiniteEtale (A : AbelianScheme S) (hn : IsUnit (n : Γ(S, ⊤))) :
    FiniteEtaleScheme S :=
  have hA (s : S) : (n : S.residueField s) ≠ 0 ∨ A.relativeDimension s = 0 :=
    .inl (S.intCast_residueField_ne_zero_of_isUnit hn s)
  have : Etale (pullback.snd (𝟙 A.toOver ^ n).left η[A.toOver].left) := by
    rw [← mulBy_eq_zpow]
    exact etale_pullback_snd_mulBy_left_zeroSection hA
  have : IsFinite (pullback.snd (𝟙 A.toOver ^ n).left η[A.toOver].left) := by
    rw [← mulBy_eq_zpow]
    exact isFinite_pullback_snd_mulBy_left_zeroSection <|
      (eq_or_ne n 0).symm.imp_right fun h s ↦
        (hA s).resolve_left (not_not.mpr (by rw [h, Int.cast_zero]))
  FiniteEtaleScheme.ofHom (pullback.snd (𝟙 A.toOver ^ n).left η[A.toOver].left)

/-- Over a connected base on which `n` is invertible, a homomorphism `ψ` kills the inclusion of
`A[n]` once it kills it after base change along a morphism `p : T ⟶ S` from a nonempty scheme: the
restriction `A[n] ⟶ B[n]` of `ψ` and the zero map are morphisms of finite étale schemes, and base
change of finite étale schemes to `T` is faithful. -/
private lemma torsionPoint_comp_eq_one [PreconnectedSpace S] (hn : IsUnit (n : Γ(S, ⊤)))
    (p : T ⟶ S) [Nonempty T] (ψ : A ⟶ B)
    (h : (Over.homMk (pullback.fst _ p) pullback.condition :
        (Over.map p).obj (Over.mk (pullback.snd (pullback.snd (𝟙 A.toOver ^ n).left
          η[A.toOver].left) p)) ⟶ _) ≫ GroupScheme.torsionPoint A.toOver n ≫ toOverHom ψ = 1) :
    GroupScheme.torsionPoint A.toOver n ≫ toOverHom ψ = 1 := by
  have hψ : (GroupScheme.torsionPoint A.toOver n ≫ toOverHom ψ) ^ n = 1 := by
    rw [← GrpObj.zpow_comp, GroupScheme.torsionPoint_zpow, one_comp]
  let q : pullback (𝟙 A.toOver ^ n).left η[A.toOver].left ⟶ S := pullback.snd _ _
  -- the restriction `A[n] ⟶ B[n]` of `ψ`, the zero map, and the base change of `A[n]` to `T`
  -- viewed over `S`
  let ψn := GroupScheme.torsionPointLift _ hψ
  let oneN := GroupScheme.torsionPointLift (1 : Over.mk q ⟶ B.toOver) (one_zpow n)
  let z : (Over.map p).obj (Over.mk (pullback.snd q p)) ⟶ Over.mk q :=
    Over.homMk (pullback.fst q p) pullback.condition
  -- By definition (`FiniteEtaleScheme.ofHom_obj`) the objects of `torsionFiniteEtale A hn` and
  -- `torsionFiniteEtale B hn` are the sources of `torsionPoint A.toOver n` and
  -- `torsionPoint B.toOver n`, so `ψn` and `oneN` are morphisms between them.
  have hab : (ObjectProperty.homMk ψn : torsionFiniteEtale A hn ⟶ torsionFiniteEtale B hn) =
      ObjectProperty.homMk oneN := by
    refine (FiniteEtaleScheme.pullback p).map_injective (ObjectProperty.hom_ext _ ?_)
    rw [FiniteEtaleScheme.pullback_map_hom, FiniteEtaleScheme.pullback_map_hom]
    ext1
    simp only [Over.pullback_map_left]
    refine pullback.hom_ext ?_ (by rw [pullback.lift_snd, pullback.lift_snd])
    rw [pullback.lift_fst, pullback.lift_fst]
    -- over `T`, the two maps agree, since they agree after the inclusion of `B[n]`
    refine congrArg Over.Hom.left
      (GroupScheme.torsionPoint_hom_ext B.toOver (y := z ≫ ψn) (y' := z ≫ oneN) ?_)
    rw [Category.assoc, Category.assoc, GroupScheme.torsionPointLift_torsionPoint,
      GroupScheme.torsionPointLift_torsionPoint, comp_one]
    exact h
  exact (GroupScheme.torsionPointLift_torsionPoint _ hψ).symm.trans
    ((congrArg (·.hom ≫ GroupScheme.torsionPoint B.toOver n) hab).trans
      (GroupScheme.torsionPointLift_torsionPoint _ _))

/-- **Killing torsion descends from one point of a connected base.** Let `S` be connected, `n` be
invertible on `S`, and `p : T ⟶ S` be a morphism from a nonempty scheme. If the base change to `T`
of a homomorphism `ψ : A ⟶ B` kills every point `y` of `A_T` with `y ^ n = 1`, then `ψ` kills every
point `x` of `A` with `x ^ n = 1`. -/
theorem comp_eq_one_of_baseChange [PreconnectedSpace S] (hn : IsUnit (n : Γ(S, ⊤)))
    (p : T ⟶ S) [Nonempty T] (ψ : A ⟶ B)
    (hψ : ∀ (X : Over T) (y : X ⟶ (A.baseChange p).toOver), y ^ n = 1 →
      y ≫ toOverHom ((baseChangeFunctor p).map ψ) = 1)
    {X : Over S} (x : X ⟶ A.toOver) (hx : x ^ n = 1) : x ≫ toOverHom ψ = 1 := by
  -- points of `A_T` with values in `Y` are points of `A` with values in `Y` viewed over `S`
  have hψ' (Y : Over T) (x : (Over.map p).obj Y ⟶ A.toOver) (hx : x ^ n = 1) :
      x ≫ toOverHom ψ = 1 := by
    let eA := GroupScheme.baseChangePointMulEquiv p (Grp.mk A.toOver) Y
    have h := GroupScheme.baseChangePointMulEquiv_naturality_right p
      (G := Grp.mk A.toOver) (H := Grp.mk B.toOver) Y (toOverHom ψ) (eA.symm x)
    rw [MulEquiv.apply_symm_apply] at h
    -- `(Over.pullback p).map (toOverHom ψ)` is `toOverHom` of the base change of `ψ`
    -- (`toGrpFunctor_map_baseChangeFunctor_map`), between group objects which are by
    -- definition those of `A.baseChange p` and `B.baseChange p` (`grpMk_baseChange_toOver`), so
    -- the point groups agree and `hψ` applies to `eA.symm x`. Rewriting is blocked by the
    -- dependent types of the point equivalences, so we `change`.
    change (GroupScheme.baseChangePointMulEquiv p (Grp.mk B.toOver) Y)
      (eA.symm x ≫ toOverHom ((baseChangeFunctor p).map ψ)) = x ≫ toOverHom ψ at h
    rw [← h, MulEquiv.map_eq_one_iff]
    exact hψ Y _ ((map_zpow _ x n).symm.trans ((congrArg _ hx).trans (map_one _)))
  -- `ψ` kills the inclusion of `A[n]`, since it does so over `T`
  have hι := torsionPoint_comp_eq_one hn p ψ (by
    rw [← Category.assoc]
    exact hψ' _ _ ((GroupScheme.exists_comp_torsionPoint_iff _).1 ⟨_, rfl⟩))
  rw [← GroupScheme.torsionPointLift_torsionPoint x hx, Category.assoc, hι, comp_one]

variable [IsCommMonObj A.toOver]

/-- **Saturation of homomorphisms under specialization.** Let `S` be connected, the group law of
`A` be commutative, `n` be invertible on `S`, and `p : T ⟶ S` be a morphism from a nonempty scheme,
such as a geometric point of `S`. If the base change to `T` of a homomorphism `ψ : A ⟶ B` is `n`
times a homomorphism `φ`, then `ψ` is `n` times a unique homomorphism `χ`, and the base change of
`χ` is `φ`. Thus restriction of homomorphisms to `T` has cokernel without `n`-torsion. -/
theorem existsUnique_comp_mulBy_eq_and_baseChange_eq [PreconnectedSpace S]
    (hn : IsUnit (n : Γ(S, ⊤))) (p : T ⟶ S) [Nonempty T] (ψ : A ⟶ B)
    (φ : A.baseChange p ⟶ B.baseChange p)
    (hφ : toOverHom φ ≫ (B.baseChange p).mulBy n = toOverHom ((baseChangeFunctor p).map ψ)) :
    (∃! χ : A ⟶ B, toOverHom χ ≫ B.mulBy n = toOverHom ψ) ∧
      ∀ χ : A ⟶ B, toOverHom χ ≫ B.mulBy n = toOverHom ψ → (baseChangeFunctor p).map χ = φ := by
  -- `S` is nonempty, so the unit `n` is not zero
  have hn0 : n ≠ 0 := fun h ↦
    S.intCast_residueField_ne_zero_of_isUnit hn (p (Classical.arbitrary T)) (by
      rw [h, Int.cast_zero])
  -- `ψ` kills the `n`-torsion of `A`, since its base change `n • φ` kills that of `A_T`
  refine ⟨(existsUnique_comp_mulBy_eq_iff_of_ne_zero hn0 ψ).mpr fun X x hx ↦
    comp_eq_one_of_baseChange hn p ψ (fun Y y hy ↦ by
      -- the unit of `(baseChangeFunctor p).obj B`, which is `B.baseChange p`
      change _ = (1 : Y ⟶ (B.baseChange p).toOver)
      refine (congrArg (y ≫ ·) hφ).symm.trans ?_
      rw [← mulBy_comp, ← Category.assoc, comp_mulBy, hy, MonObj.one_comp]) x hx, fun χ hχ ↦ ?_⟩
  let χT : A.baseChange p ⟶ B.baseChange p := (baseChangeFunctor p).map χ
  -- the base change of `χ` is `φ` up to `n`-torsion, which homomorphisms over `T` do not have
  have h : toOverHom χT ≫ (B.baseChange p).mulBy n = toOverHom φ ≫ (B.baseChange p).mulBy n := by
    rw [toOverHom_baseChangeFunctor_map] at hφ
    rw [hφ, ← pullback_map_mulBy, ← hχ, Functor.map_comp]
    exact congrArg (· ≫ _) (toOverHom_baseChangeFunctor_map p χ)
  rw [comp_mulBy, comp_mulBy] at h
  exact toOverHom_injective
    ((zpow_left_inj_of_ne_zero hn0 (h := toOverHom χT) (h' := toOverHom φ)).mp h)

end TauCeti.AlgebraicGeometry.AbelianScheme
