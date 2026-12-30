/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.OfClass
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.ThetaDivisor.Basic
import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy
import TauCeti.CategoryTheory.Yoneda

/-!
# The theta divisor of a class of degree one

Let `X` be a smooth proper geometrically connected curve of genus `g > 0` over a field `k`, and let
`α` be a global section of `Pic¹_{X/k}`, for instance the class of a divisor of degree one on `X`.
Then `(g-1)α` is a section of `Pic^{g-1}_{X/k}`, and the **theta divisor of `α`** is the translate

  `θ_α = W_{g-1} - (g-1)α`

to the Jacobian of the locus `W_{g-1}` of effective classes, with its scheme structure
(`thetaDivisorOfClass`). The class `α` need not be effective, and `X` need not have a rational
point. This is a translate of the theta divisor of a pointed curve
(`TauCeti.AlgebraicGeometry.thetaDivisor`), which is the case of the class of a rational point
(`thetaDivisorOfClass_abelMapToPicOneFppf_basePoint`).

* `θ_α` is an effective Cartier divisor (`isEffectiveCartier_thetaDivisorOfClass`), and its closed
  subscheme is geometrically integral (`geometricallyIntegral_thetaDivisorOfClass`).
* It is the scheme-theoretic image of the morphism `D ↦ 𝒪(D) - (g-1)α` on effective divisors of
  degree `g - 1` (`thetaDivisorOfClass_eq_ker_abelMorphismOfDegree_comp`).
* A field-valued point `a` of the Jacobian lies on `θ_α` exactly when `a + (g-1)α` is the class of a
  line bundle with a nonzero global section (`exists_comp_subschemeι_thetaDivisorOfClass_eq_iff`).
* **Change of class.** If `α' = α + c` with `c` a point of the Jacobian, then `θ_{α'}` is the
  translate of `θ_α` by `-(g-1)c` (`thetaDivisorOfClass_eq_map_mulLeft`).
* In genus one `θ_α` is the origin of the Jacobian, for every `α`
  (`thetaDivisorOfClass_of_genus_eq_one`). In genus two it is the image of the curve under the
  Abel–Jacobi morphism `x ↦ 𝒪(x) - α` (`thetaDivisorOfClass_of_genus_eq_two`).

In genus zero there is no theta divisor. There `thetaDivisorOfClass` has the junk value for the
degree `0 = 0 - 1`; the results which need it assume `0 < g`.

## Main declarations

* `TauCeti.AlgebraicGeometry.thetaDivisorOfClass`: the theta divisor of a class of degree one, as
  an ideal sheaf on the Jacobian;
* `TauCeti.AlgebraicGeometry.isEffectiveCartier_thetaDivisorOfClass`: it is an effective Cartier
  divisor;
* `TauCeti.AlgebraicGeometry.thetaDivisorOfClass_eq_comap_mulLeft`,
  `TauCeti.AlgebraicGeometry.thetaDivisorOfClass_eq_map_mulLeft`: its behaviour under a change of
  the class;
* `TauCeti.AlgebraicGeometry.thetaDivisorOfClass_abelMapToPicOneFppf_basePoint`: the comparison
  with the theta divisor of a pointed curve.

## References

* X. Yuan, *Arithmetic bigness and a uniform Bogomolov-type result*, arXiv:2108.05625v4,
  Theorem A.3, for the theta divisor of a divisor of degree one.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]
  (α : (relativePicardDegreeFppfSubfunctor (X ↘ Spec (.of k)) 1).toFunctor.obj
    (op (Over.mk (𝟙 (Spec (.of k))))))

/-- The **theta divisor `θ_α` of a class `α` of degree one** on a curve `X` of genus `g > 0`, as an
ideal sheaf on the Jacobian: the translate `W_{g-1} - (g-1)α` of the locus `W_{g-1}` of effective
classes. Equivalently, it is the ideal sheaf of the scheme-theoretic image of `D ↦ 𝒪(D) - (g-1)α`
(`thetaDivisorOfClass_eq_ker_abelMorphismOfDegree_comp`). In genus zero this is a junk value. -/
def thetaDivisorOfClass : (jacobian (X ↘ Spec (.of k))).toScheme.IdealSheafData :=
  effectivePicardLocusTranslate
    (picardComponentZSMul α (X.genus k - 1 : ℕ) (mul_one _))
    (jacobianRepresentableBy (X ↘ Spec (.of k)))

/-- The theta divisor of `α`, in terms of `effectivePicardLocusTranslate`. If `g > 0`, the natural
subtraction `g - 1` can be avoided by using `thetaDivisorOfClass_eq_effectivePicardLocusTranslate`
instead. -/
theorem thetaDivisorOfClass_def :
    thetaDivisorOfClass k X α = effectivePicardLocusTranslate
      (picardComponentZSMul α (X.genus k - 1 : ℕ) (mul_one _))
      (jacobianRepresentableBy (X ↘ Spec (.of k))) :=
  (rfl)

variable {d : ℕ}

/-- **The theta divisor of `α` is the translate of `W_{g-1}`** to the Jacobian by `-(g-1)α`. The
degree `g - 1` is written as `d` with `d + 1 = g`. -/
theorem thetaDivisorOfClass_eq_effectivePicardLocusTranslate (hd : d + 1 = X.genus k) :
    thetaDivisorOfClass k X α = effectivePicardLocusTranslate
      (picardComponentZSMul α d (mul_one _)) (jacobianRepresentableBy (X ↘ Spec (.of k))) := by
  obtain rfl : d = X.genus k - 1 := by omega
  rfl

/-- **The theta divisor of `α` is the image of `D ↦ 𝒪(D) - (g-1)α`**: it is the ideal sheaf of the
scheme-theoretic image of this morphism, on any scheme representing the effective divisors of
degree `d = g - 1`. -/
theorem thetaDivisorOfClass_eq_ker_abelMorphismOfDegree_comp (hd : d + 1 = X.genus k)
    {D : Over (Spec (.of k))}
    (rD : (relativeEffectiveCartierDegreeSubfunctor (X ↘ Spec (.of k)) d).toFunctor.RepresentableBy
      D) :
    thetaDivisorOfClass k X α =
      (abelMorphismOfDegree (X ↘ Spec (.of k)) rD
          (picardComponentRepresentableBy (X ↘ Spec (.of k)) d) ≫
        (picardComponentIsoOfSection (picardComponentZSMul α d (mul_one _))
          (jacobianRepresentableBy (X ↘ Spec (.of k)))).hom).left.ker := by
  rw [thetaDivisorOfClass_eq_effectivePicardLocusTranslate k X α hd]
  exact effectivePicardLocusTranslate_eq_ker_abelMorphismOfDegree_comp _ _ rD

/-- **The theta divisor of `α` is an effective Cartier divisor** on the Jacobian of a curve of
positive genus. -/
theorem isEffectiveCartier_thetaDivisorOfClass (hg : 0 < X.genus k) :
    (thetaDivisorOfClass k X α).IsEffectiveCartier :=
  isEffectiveCartier_effectivePicardLocusTranslate (by omega) _ _

/-- The closed subscheme of the theta divisor of `α` is geometrically integral. In particular the
theta divisor is reduced and irreducible, also after extension of the base field. -/
theorem geometricallyIntegral_thetaDivisorOfClass :
    GeometricallyIntegral ((thetaDivisorOfClass k X α).subschemeι ≫
      (jacobian (X ↘ Spec (.of k))).toOver.hom) :=
  geometricallyIntegral_effectivePicardLocusTranslate _ _

/-- **The theta divisor of the class of a rational point `x₀`** is the theta divisor of the pointed
curve `(X, x₀)`. -/
theorem thetaDivisorOfClass_abelMapToPicOneFppf_basePoint {x₀ : Spec (.of k) ⟶ X}
    (hx₀ : x₀ ≫ X ↘ Spec (.of k) = 𝟙 _) :
    thetaDivisorOfClass k X ((abelMapToPicOneFppf (X ↘ Spec (.of k))).app
      (op (Over.mk (𝟙 (Spec (.of k))))) ⟨basePoint hx₀ _⟩) = thetaDivisor k X hx₀ := by
  rw [thetaDivisorOfClass_def, picardComponentZSMul_abelMapToPicOneFppf_basePoint, thetaDivisor_def]

/-! ### The points of the theta divisor -/

/-- **The points of the theta divisor of `α`.** A morphism `a` to the Jacobian factors through the
closed subscheme of the theta divisor exactly when its translate `a + (g-1)α` factors through
`W_{g-1}`. -/
theorem exists_comp_subschemeι_thetaDivisorOfClass_eq_iff_exists_comp_effectivePicardLocusι
    (hd : d + 1 = X.genus k) {T : Over (Spec (.of k))}
    (a : T ⟶ (jacobian (X ↘ Spec (.of k))).toOver) :
    (∃ p : T.left ⟶ (thetaDivisorOfClass k X α).subscheme,
        p ≫ (thetaDivisorOfClass k X α).subschemeι = a.left) ↔
      ∃ q : T ⟶ effectivePicardLocus (X ↘ Spec (.of k)) d,
        q ≫ effectivePicardLocusι (X ↘ Spec (.of k)) d =
          a ≫ (picardComponentIsoOfSection (picardComponentZSMul α d (mul_one _))
            (jacobianRepresentableBy (X ↘ Spec (.of k)))).inv := by
  rw [thetaDivisorOfClass_eq_effectivePicardLocusTranslate k X α hd]
  exact exists_comp_subschemeι_effectivePicardLocusTranslate_iff_exists_comp_effectivePicardLocusι
    _ _ a

section FieldPoint

variable {K : Type u} [Field K] {g : Spec (.of K) ⟶ Spec (.of k)}

/-- **The field-valued points of the theta divisor of `α`.** Let `K` be a field, `a` a `K`-point of
the Jacobian, and `L` a line bundle on `X_K` whose class is `a + (g-1)α_K`. Then `a` lies on the
theta divisor exactly when `L` has a nonzero global section. If `K` is algebraically closed, such an
`L` always exists, by `exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed`. -/
-- The type of the first summand is given explicitly, as in
-- `picardComponentRepresentableBy_homEquiv_comp_picardComponentIsoOfSection_inv_val`.
theorem exists_comp_subschemeι_thetaDivisorOfClass_eq_iff (hd : d + 1 = X.genus k)
    {a : Over.mk g ⟶ (jacobian (X ↘ Spec (.of k))).toOver}
    {L : InvertibleSheaf (pullback g (X ↘ Spec (.of k)))}
    (hL : (relativePicardToFppfSheaf (X ↘ Spec (.of k))).app (op (Over.mk g))
        (relativePicardAddPresheafMk (X ↘ Spec (.of k)) (op (Over.mk g)) (LineBundleClass.mk L)) =
      HAdd.hAdd (α := ((relativePicardFppfSheaf (X ↘ Spec (.of k))).obj ⋙
          forget AddCommGrpCat).obj (op (Over.mk g)))
        ((relativePicardDegreeZeroFppfSheafι (X ↘ Spec (.of k))).hom.app (op (Over.mk g))
          ((jacobianRepresentableBy (X ↘ Spec (.of k))).homEquiv a))
        ((d : ℤ) • ((relativePicardFppfSheaf (X ↘ Spec (.of k))).obj ⋙ forget AddCommGrpCat).map
          (Over.mkIdTerminal.from (Over.mk g)).op α.val)) :
    (∃ p : Spec (.of K) ⟶ (thetaDivisorOfClass k X α).subscheme,
        p ≫ (thetaDivisorOfClass k X α).subschemeι = a.left) ↔ Nontrivial Γ(L.obj, ⊤) := by
  rw [thetaDivisorOfClass_eq_effectivePicardLocusTranslate k X α hd]
  refine exists_comp_subschemeι_effectivePicardLocusTranslate_eq_iff ?_
  rw [hL, picardComponentRepresentableBy_homEquiv_toUnit_comp_picardComponentZSMul_val]

/-- A geometric point `a` of the Jacobian lies on the theta divisor of `α` exactly when
`a + (g-1)α` is the class of a line bundle with a nonzero global section. -/
theorem exists_comp_subschemeι_thetaDivisorOfClass_eq_iff_exists [IsAlgClosed K]
    (hd : d + 1 = X.genus k) (a : Over.mk g ⟶ (jacobian (X ↘ Spec (.of k))).toOver) :
    (∃ p : Spec (.of K) ⟶ (thetaDivisorOfClass k X α).subscheme,
        p ≫ (thetaDivisorOfClass k X α).subschemeι = a.left) ↔
      ∃ L : InvertibleSheaf (pullback g (X ↘ Spec (.of k))), Nontrivial Γ(L.obj, ⊤) ∧
        (relativePicardToFppfSheaf (X ↘ Spec (.of k))).app (op (Over.mk g))
            (relativePicardAddPresheafMk (X ↘ Spec (.of k)) (op (Over.mk g))
              (LineBundleClass.mk L)) =
          HAdd.hAdd (α := ((relativePicardFppfSheaf (X ↘ Spec (.of k))).obj ⋙
              forget AddCommGrpCat).obj (op (Over.mk g)))
            ((relativePicardDegreeZeroFppfSheafι (X ↘ Spec (.of k))).hom.app (op (Over.mk g))
              ((jacobianRepresentableBy (X ↘ Spec (.of k))).homEquiv a))
            ((d : ℤ) • ((relativePicardFppfSheaf (X ↘ Spec (.of k))).obj ⋙
              forget AddCommGrpCat).map (Over.mkIdTerminal.from (Over.mk g)).op α.val) := by
  rw [thetaDivisorOfClass_eq_effectivePicardLocusTranslate k X α hd,
    exists_comp_subschemeι_effectivePicardLocusTranslate_eq_iff_exists,
    picardComponentRepresentableBy_homEquiv_toUnit_comp_picardComponentZSMul_val]

end FieldPoint

/-! ### Change of the class -/

variable {k X α}
  {β : (relativePicardDegreeFppfSubfunctor (X ↘ Spec (.of k)) 1).toFunctor.obj
    (op (Over.mk (𝟙 (Spec (.of k)))))}
  {c : 𝟙_ (Over (Spec (.of k))) ⟶ (jacobian (X ↘ Spec (.of k))).toOver}

/-- If `β = α + c`, then `n • β` is the translate of `n • α` by `c ^ n`. -/
private theorem picardComponentZSMul_eq_comp_inv (n : ℕ)
    (hc : β.val = HAdd.hAdd (α := ((relativePicardFppfSheaf (X ↘ Spec (.of k))).obj ⋙
        forget AddCommGrpCat).obj (op (Over.mk (𝟙 (Spec (.of k))))))
      ((relativePicardDegreeZeroFppfSheafι (X ↘ Spec (.of k))).hom.app _
        ((jacobianRepresentableBy (X ↘ Spec (.of k))).homEquiv c)) α.val) :
    picardComponentZSMul β n (mul_one _) = (c ^ n) ≫
      (picardComponentIsoOfSection (picardComponentZSMul α n (mul_one _))
        (jacobianRepresentableBy (X ↘ Spec (.of k)))).inv := by
  refine (picardComponentRepresentableBy _ n).homEquiv.injective (Subtype.ext ?_)
  let r := jacobianRepresentableBy (X ↘ Spec (.of k))
  have hpow : r.homEquiv (c ^ n) = n • r.homEquiv c := by
    rw [← r.homMulEquivOfMapMul_toAdd (jacobianRepresentableBy_homEquiv_mul _), map_pow, toAdd_pow,
      r.homMulEquivOfMapMul_toAdd]
    -- The two multiples are taken in the group of sections and in its image under `forget`.
    rfl
  rw [picardComponentRepresentableBy_homEquiv_comp_picardComponentIsoOfSection_inv_val,
    toUnit_unit, Category.id_comp, picardComponentRepresentableBy_homEquiv_picardComponentZSMul_val,
    picardComponentRepresentableBy_homEquiv_picardComponentZSMul_val, hc, hpow]
  refine (smul_add _ _ _).trans (congrArg (· + _) ?_)
  rw [natCast_zsmul]
  exact (map_nsmul ((relativePicardDegreeZeroFppfSheafι (X ↘ Spec (.of k))).hom.app _).hom
    n _).symm

/-- **Change of the class.** If `β = α + c` for a point `c` of the Jacobian, then `θ_β` is the
inverse image of `θ_α` under the translation `a ↦ (g-1)c + a` of the Jacobian. -/
theorem thetaDivisorOfClass_eq_comap_mulLeft
    (hc : β.val = HAdd.hAdd (α := ((relativePicardFppfSheaf (X ↘ Spec (.of k))).obj ⋙
        forget AddCommGrpCat).obj (op (Over.mk (𝟙 (Spec (.of k))))))
      ((relativePicardDegreeZeroFppfSheafι (X ↘ Spec (.of k))).hom.app _
        ((jacobianRepresentableBy (X ↘ Spec (.of k))).homEquiv c)) α.val) :
    thetaDivisorOfClass k X β =
      (thetaDivisorOfClass k X α).comap (MonObj.mulLeft (c ^ (X.genus k - 1))).left := by
  rw [thetaDivisorOfClass_def, thetaDivisorOfClass_def, picardComponentZSMul_eq_comp_inv _ hc]
  exact effectivePicardLocusTranslate_comp_inv_eq_comap_mulLeft _ _
    (jacobianRepresentableBy_homEquiv_mul _) _

/-- **Change of the class.** If `β = α + c` for a point `c` of the Jacobian, then `θ_β` is the
translate of `θ_α` by `-(g-1)c`, that is, its image under the translation `a ↦ -(g-1)c + a` of the
Jacobian. -/
theorem thetaDivisorOfClass_eq_map_mulLeft
    (hc : β.val = HAdd.hAdd (α := ((relativePicardFppfSheaf (X ↘ Spec (.of k))).obj ⋙
        forget AddCommGrpCat).obj (op (Over.mk (𝟙 (Spec (.of k))))))
      ((relativePicardDegreeZeroFppfSheafι (X ↘ Spec (.of k))).hom.app _
        ((jacobianRepresentableBy (X ↘ Spec (.of k))).homEquiv c)) α.val) :
    thetaDivisorOfClass k X β =
      (thetaDivisorOfClass k X α).map (MonObj.mulLeft (c ^ (X.genus k - 1))⁻¹).left := by
  rw [thetaDivisorOfClass_def, thetaDivisorOfClass_def, picardComponentZSMul_eq_comp_inv _ hc]
  exact effectivePicardLocusTranslate_comp_inv_eq_map_mulLeft _ _
    (jacobianRepresentableBy_homEquiv_mul _) _

/-! ### Genus one and genus two -/

variable (k X α)

/-- **In genus one the theta divisor of every class of degree one is the origin** of the
Jacobian. -/
theorem thetaDivisorOfClass_of_genus_eq_one (hg : X.genus k = 1) :
    thetaDivisorOfClass k X α = η[(jacobian (X ↘ Spec (.of k))).toOver].left.ker := by
  rw [thetaDivisorOfClass_eq_effectivePicardLocusTranslate k X α (d := 0) hg.symm]
  refine effectivePicardLocusTranslate_of_degree_zero_of_val_eq_zero _
    (jacobianRepresentableBy_homEquiv_mul _) ?_
  rw [picardComponentRepresentableBy_homEquiv_picardComponentZSMul_val]
  exact zero_smul ℤ _

/-- **In genus two the theta divisor of `α` is the image of the curve** under the Abel–Jacobi
morphism `x ↦ 𝒪(x) - α`. The transport `eqToHom` identifies `Pic⁰_{X/k}` with the scheme underlying
the Jacobian. -/
theorem thetaDivisorOfClass_of_genus_eq_two (hg : X.genus k = 2) :
    thetaDivisorOfClass k X α =
      (abelJacobiOfClass (X ↘ Spec (.of k)) α ≫
        eqToHom (jacobian_toOver (X ↘ Spec (.of k))).symm).left.ker := by
  have hα : (picardComponentRepresentableBy (X ↘ Spec (.of k)) 1).homEquiv
      (picardComponentZSMul α 1 (mul_one _)) = α := Subtype.ext <| by
    rw [picardComponentRepresentableBy_homEquiv_picardComponentZSMul_val]
    exact one_smul ℤ _
  -- The comparison of the two representations of `Pic⁰_{X/k}` is the transport along
  -- `jacobian_toOver`.
  have he : ((picardComponentZeroRepresentableBy (X ↘ Spec (.of k))).uniqueUpToIso
      (jacobianRepresentableBy (X ↘ Spec (.of k)))).hom =
        eqToHom (jacobian_toOver (X ↘ Spec (.of k))).symm := by
    apply (jacobianRepresentableBy (X ↘ Spec (.of k))).homEquiv.injective
    rw [Functor.RepresentableBy.homEquiv_uniqueUpToIso_hom, jacobianRepresentableBy_homEquiv,
      eqToHom_trans, eqToHom_refl]
  rw [thetaDivisorOfClass_eq_ker_abelMorphismOfDegree_comp k X α hg.symm
      (curveDegreeOneRepresentableBy _)]
  -- `rw` cannot see through the cast in the degree `((1 : ℕ) : ℤ)` of the component.
  have h := abelMorphismToPicardComponent_comp_picardComponentIsoOfSection_hom
    (picardComponentZSMul α 1 (mul_one _)) (jacobianRepresentableBy (X ↘ Spec (.of k)))
  rw [hα, he, ← abelMorphismOfDegree_curveDegreeOneRepresentableBy] at h
  exact congrArg (fun φ ↦ φ.left.ker) h

end

end TauCeti.AlgebraicGeometry
