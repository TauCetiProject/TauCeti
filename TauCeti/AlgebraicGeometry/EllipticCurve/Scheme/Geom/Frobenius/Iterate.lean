/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Frobenius.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Hom.Basic
import TauCeti.AlgebraicGeometry.Frobenius.Thickening
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.BaseChange

/-!
# Iterated relative Frobenius of an elliptic curve and its kernel

Let `E` be an elliptic curve over a scheme `S` of characteristic `p`. The `n`-fold relative
Frobenius `F^n : E ⟶ E^{(p^n)}` is an isogeny of degree `p ^ n`, to the canonical base change of
`E` along the `n`-fold absolute Frobenius of `S`.

Its kernel is the divisor `p ^ n [0]`: followed by the projection `E^{(p^n)} ⟶ E`, the isogeny `F^n`
is the absolute Frobenius of `E`, which raises a local equation of the zero section to its
`p ^ n`-th power. Hence `p ^ n [0]` is a subgroup scheme of `E`, that is, the zero section is a
point of exact order `p ^ n` in the sense of Drinfeld, Katz and Mazur, over every base of
characteristic `p`. No hypothesis is made on the fibres of `E` or on the base.

## Main definitions

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.iterateRelativeFrobenius`: the `n`-fold relative
  Frobenius `E ⟶ E^{(p^n)}`, as a homomorphism of commutative group schemes.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.iterateRelativeFrobenius_succ_left`: `F^(n+1)` is
  `F^n` followed by the relative Frobenius of `E^{(p^n)}`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isogenyOfDegree_iterateRelativeFrobenius`: it is an
  isogeny of degree `p ^ n`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.ker_kernel_ι_iterateRelativeFrobenius`: its kernel is
  the closed subscheme `p ^ n [0]` of `E`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isOfExactOrder_one_prime_pow` and
  `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isCyclicSubgroup_ker_zero_pow`: the zero section has
  exact order `p ^ n`, and the kernel of `F^n` is a cyclic subgroup of order `p ^ n`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, §2.8 and §5.3.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) (p : ℕ) [Fact p.Prime]
  (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ)

/-- The `n`-fold relative Frobenius `F^n : E ⟶ E^{(p^n)}`, as a homomorphism to the canonical base
change of `E` along the `n`-fold absolute Frobenius of the base. -/
noncomputable def iterateRelativeFrobenius :
    E.toCommGrp ⟶ (E.baseChange (S.iterateFrobenius p hS n)).toCommGrp :=
  S.iterateRelativeFrobeniusCommGrpHom p hS n E.toCommGrp ≫
    (E.baseChangeCommGrpIso (S.iterateFrobenius p hS n)).inv

/-- The `n`-fold relative Frobenius is that of the commutative group scheme of `E`, followed by the
comparison of its `n`-th Frobenius twist with the canonical elliptic base change. -/
theorem iterateRelativeFrobenius_eq_iterateRelativeFrobeniusCommGrpHom_comp :
    E.iterateRelativeFrobenius p hS n = S.iterateRelativeFrobeniusCommGrpHom p hS n E.toCommGrp ≫
      (E.baseChangeCommGrpIso (S.iterateFrobenius p hS n)).inv :=
  (rfl)

/-- The underlying map of the `n`-fold relative Frobenius is that of the scheme `E` over `S`,
followed by the comparison with the canonical elliptic base change. -/
theorem iterateRelativeFrobenius_left :
    (E.iterateRelativeFrobenius p hS n).hom.hom.hom.left =
      E.structureMap.iterateRelativeFrobenius p hS n ≫
        (E.baseChangeIso (S.iterateFrobenius p hS n)).inv := by
  simp only [iterateRelativeFrobenius_eq_iterateRelativeFrobeniusCommGrpHom_comp, Over.mk_left,
    CommGrp.comp_hom, Grp.comp', Mon.comp_hom', Over.comp_left,
    Scheme.iterateRelativeFrobeniusCommGrpHom_hom_hom_hom_left, Over.mk_hom,
    baseChangeCommGrpIso_inv_left]
  -- `rfl`: both sides are now the same composite, except that its middle object is the scheme
  -- underlying `(Over.pullback _).mapCommGrp.obj E.toCommGrp` on the left and `pullback _ _` on the
  -- right. These agree by definition, and `simp` cannot rewrite an object which the types of the
  -- two morphisms depend on.
  rfl

/-- The `n`-fold relative Frobenius of `E` agrees with that of the scheme `E` over `S` through the
canonical base-change comparison. -/
@[reassoc (attr := simp)]
theorem iterateRelativeFrobenius_left_baseChangeIso_hom :
    (E.iterateRelativeFrobenius p hS n).hom.hom.hom.left ≫
        (E.baseChangeIso (S.iterateFrobenius p hS n)).hom =
      E.structureMap.iterateRelativeFrobenius p hS n := by
  simp [iterateRelativeFrobenius_left]

/-- The zeroth iterate is the identity, under the projection of the base change of `E` along `F_S^0`
to `E`. -/
@[reassoc]
theorem iterateRelativeFrobenius_zero_left_baseChangeIso_hom_fst :
    (E.iterateRelativeFrobenius p hS 0).hom.hom.hom.left ≫
        (E.baseChangeIso (S.iterateFrobenius p hS 0)).hom ≫ pullback.fst _ _ = 𝟙 E.carrier := by
  simp

/-- The first iterate is the relative Frobenius of `E`, under the canonical identification of the
base changes of `E` along `F_S^1` and `F_S`. -/
@[reassoc]
theorem iterateRelativeFrobenius_one_left_baseChangeMap :
    (E.iterateRelativeFrobenius p hS 1).hom.hom.hom.left ≫
        E.baseChangeMap (𝟙 S) ((Category.id_comp _).trans (S.iterateFrobenius_one hS).symm) =
      (E.relativeFrobenius p hS).hom.hom.hom.left := by
  rw [← cancel_mono (E.baseChangeIso (S.frobenius p hS)).hom]
  ext <;> simp

/-- The `(n + 1)`-fold relative Frobenius of `E` is the `n`-fold one followed by the relative
Frobenius of the twist `E^{(p^n)}`, under the canonical comparison
`(E^{(p^n)})^{(p)} ⟶ E^{(p^(n+1))}` of base changes of `E`. -/
theorem iterateRelativeFrobenius_succ_left :
    (E.iterateRelativeFrobenius p hS (n + 1)).hom.hom.hom.left =
      (E.iterateRelativeFrobenius p hS n).hom.hom.hom.left ≫
        ((E.baseChange (S.iterateFrobenius p hS n)).relativeFrobenius p hS).hom.hom.hom.left ≫
          baseChangeLift (h := 𝟙 S) (E.isPullback_baseChange (S.iterateFrobenius p hS (n + 1)))
            (((E.baseChange (S.iterateFrobenius p hS n)).isPullback_baseChange
              (S.frobenius p hS)).paste_horiz (E.isPullback_baseChange _)).toCommSq
            (by rw [Category.id_comp, Scheme.iterateFrobenius_succ,
              Scheme.frobenius_naturality hS hS]) := by
  apply (E.isPullback_baseChange (S.iterateFrobenius p hS (n + 1))).hom_ext
  · simp [Scheme.iterateFrobenius_succ,
      Scheme.frobenius_naturality _ (Scheme.natCast_eq_zero_of_hom E.structureMap hS)]
  · simp [hom_hom_hom_left_comp_structureMap]

/-- The `n`-fold relative Frobenius is a finite flat surjective homomorphism. -/
instance isIsogeny_iterateRelativeFrobenius : IsIsogeny (E.iterateRelativeFrobenius p hS n) := by
  have : Smooth E.structureMap := SmoothOfRelativeDimension.smooth 1 _
  apply (isIsogeny_iff _).mpr
  rw [iterateRelativeFrobenius_left]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The `n`-fold relative Frobenius has rank `p ^ n` everywhere. -/
@[simp]
theorem finrank_iterateRelativeFrobenius
    (x : (E.baseChange (S.iterateFrobenius p hS n)).carrier) :
    (E.iterateRelativeFrobenius p hS n).hom.hom.hom.left.finrank x = p ^ n := by
  have h := Scheme.Hom.finrank_comp_right_of_isIso
    (E.iterateRelativeFrobenius p hS n).hom.hom.hom.left
    (E.baseChangeIso (S.iterateFrobenius p hS n)).hom x
  rw [iterateRelativeFrobenius_left_baseChangeIso_hom,
    Scheme.Hom.finrank_iterateRelativeFrobenius_of_smoothOfRelativeDimension _ p hS n 1] at h
  simpa using h.symm

/-- The `n`-fold relative Frobenius is an isogeny of constant degree `p ^ n`. -/
theorem isogenyOfDegree_iterateRelativeFrobenius :
    GroupScheme.IsogenyOfDegree (E.iterateRelativeFrobenius p hS n).hom (p ^ n) where
  isIsogeny := (E.isIsogeny_iterateRelativeFrobenius p hS n).isIsogeny
  degree_eq s := by
    rw [GroupScheme.degree_eq_finrank]
    exact E.finrank_iterateRelativeFrobenius p hS n _

/-! ### The kernel -/

/-- **The inverse image of the origin under `F^n` is `p ^ n [0]`**: the ideal sheaf of the zero
section of `E^{(p^n)}` pulls back along the `n`-fold relative Frobenius to the `p ^ n`-th power of
that of the zero section of `E`. -/
@[simp]
theorem ker_zero_comap_iterateRelativeFrobenius :
    (E.baseChange (S.iterateFrobenius p hS n)).zero.ker.comap
        (E.iterateRelativeFrobenius p hS n).hom.hom.hom.left =
      E.zero.ker ^ p ^ n := by
  -- the zero section of the twist is the pullback of the zero section of `E`
  have h := (E.isPullback_baseChange (S.iterateFrobenius p hS n)).ker_eq_comap_of_comp_eq_id
    E.zero_comp (E.baseChange (S.iterateFrobenius p hS n)).zero_comp (by simp)
  rw [h, ← Scheme.IdealSheafData.comap_comp, iterateRelativeFrobenius_left_baseChangeIso_hom_assoc,
    Scheme.Hom.iterateRelativeFrobenius_fst]
  exact Scheme.IdealSheafData.comap_iterateFrobenius_eq_pow_of_locallyPrincipal _
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension E.zero
      E.zero_comp).isEffectiveCartier.locallyPrincipal n

/-- **The kernel of the `n`-fold relative Frobenius is `p ^ n [0]`**, as a closed subscheme of
`E`. -/
@[simp]
theorem ker_kernel_ι_iterateRelativeFrobenius :
    (kernel.ι ((CommGrp.forget₂Grp (Over S)).map
      (E.iterateRelativeFrobenius p hS n))).hom.hom.left.ker = E.zero.ker ^ p ^ n := by
  rw [← ker_zero_comap_iterateRelativeFrobenius E p hS n]
  -- the kernel is the fibre of `F^n` over the unit of the group law, which is the zero section
  have h : IsPullback
      (kernel.ι ((CommGrp.forget₂Grp (Over S)).map
        (E.iterateRelativeFrobenius p hS n))).hom.hom.left
      (kernel ((CommGrp.forget₂Grp (Over S)).map (E.iterateRelativeFrobenius p hS n))).X.hom
      (E.iterateRelativeFrobenius p hS n).hom.hom.hom.left
      (E.baseChange (S.iterateFrobenius p hS n)).zero := by
    rw [← one_left]
    -- `CommGrp.forget₂Grp` keeps the underlying morphism of schemes, by definition
    exact GroupScheme.isPullback_kernel_left _
  exact Scheme.IdealSheafData.ker_eq_comap_of_isPullback _ h

include hS in
/-- **The zero section has exact order `p ^ n`** over every base of characteristic `p`: the divisor
`p ^ n [0]` is a subgroup scheme of `E`. -/
theorem isOfExactOrder_one_prime_pow : E.IsOfExactOrder 1 (p ^ n) := by
  -- the divisor `p ^ n [0]` is the kernel of the `n`-fold relative Frobenius
  rw [isOfExactOrder_iff_of_multiplesDivisor_eq (multiplesDivisor_one_left (p ^ n)),
    ← E.ker_zero_comap_iterateRelativeFrobenius p hS n]
  let F : Over.mk E.structureMap ⟶
      Over.mk (E.baseChange (S.iterateFrobenius p hS n)).structureMap :=
    (E.iterateRelativeFrobenius p hS n).hom.hom.hom
  have hF : μ[Over.mk E.structureMap] ≫ F = (F ⊗ₘ F) ≫ μ[Over.mk _] := IsMonHom.mul_hom F
  exact GroupScheme.exists_grpObj_isMonHom_comap (f := 𝟙 S) (g := F.left)
    (by rw [Category.comp_id, Over.w F])
    (by simpa only [Over.comp_left, Over.tensorHom_left] using congrArg Over.Hom.left hF) _
    (isCyclicSubgroup_one_iff.mpr rfl).exists_grpObj_isMonHom

include hS in
/-- **The kernel `p ^ n [0]` of the `n`-fold relative Frobenius is a cyclic subgroup** of order
`p ^ n`, generated by the zero section. -/
theorem isCyclicSubgroup_ker_zero_pow : E.IsCyclicSubgroup (E.zero.ker ^ p ^ n) (p ^ n) := by
  simpa using (E.isOfExactOrder_one_prime_pow p hS n).isCyclicSubgroup_multiplesDivisor

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
