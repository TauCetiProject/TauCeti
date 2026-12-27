/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Norm.Pullback
public import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import TauCeti.Algebra.Group.Coprime
import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import TauCeti.CategoryTheory.Sites.Whiskering

/-!
# Norms of rational divisor classes and the cokernel of `Pic(X) → Pic_{X/k}(k)`

Let `X` be a scheme over a field `k` and `L/k` a finite field extension, and write
`π : X_L = Spec L ×_k X ⟶ X` for the projection. Suppose that `X_L` is integral, universally closed
and quasi-separated over `L` and has an `L`-rational point. Then every section `c` of the relative
Picard sheaf `Pic_{X/k}(k)`, a `k`-rational divisor class which need not be the class of a line
bundle on `X`, is represented after restriction to `L` by a line bundle `M` on `X_L`. Its norm
`Norm_π M` is a line bundle on `X` itself, whose class in `Pic_{X/k}(k)` is `[L : k] • c`
(`TauCeti.AlgebraicGeometry.picardSheafPoints.ofLineBundleClass_norm_eq_finrank_smul`).

The proof compares the two pullbacks of `M` to `X_L ×_X X_L = X_{L ⊗_k L}`. Both represent the
restriction of `c`, and since `X_L` has a rational point, `Pic(X_T) / Pic(T) → Pic_{X/k}(T)` is
injective for every scheme `T` over `L`; for `T = Spec (L ⊗_k L)`, an Artinian ring, `Pic(T)` is
trivial, so the two pullbacks are equal
(`TauCeti.AlgebraicGeometry.picardSheafPoints.pullback_fst_eq_pullback_snd`). Then
`π^* Norm_π M = M ^ [L : k]`
(`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_norm_of_isPullback_specMap`), and since
`Pic_{X/k}` is an fppf sheaf, a section over `k` is determined by its restriction to `L`. The
extension `L/k` need not be separable.

Consequently the cokernel of `Pic(X) → Pic_{X/k}(k)` is killed by the degree of every finite
extension over which `X` acquires a rational point
(`TauCeti.AlgebraicGeometry.picardSheafPoints.finrank_smul_mem_range_ofLineBundleClass`). In
particular, if `X` is universally closed, quasi-separated and geometrically integral over `k`, the
residue degree `[κ(x) : k]` of every point `x` kills it, since `X` acquires the rational point
`Spec κ(x) ⟶ X_{κ(x)}`
(`TauCeti.AlgebraicGeometry.picardSheafPoints.residueDegree_smul_mem_range_ofLineBundleClass`;
the residue degree is `0` when `κ(x)` is infinite over `k`). If `X`
has rational points over two finite extensions of coprime degrees, then every `k`-rational
divisor class is the class of a line bundle on `X`
(`TauCeti.AlgebraicGeometry.picardSheafPoints.ofLineBundleClass_surjective_of_coprime`). For
instance, this applies to a geometrically integral proper curve with a closed point of degree two
and a closed point of odd degree, over whose residue fields it acquires rational points. Without
such points the map need not be surjective: for the pointless real conic, `Pic(X) = 2ℤ` while
`Pic_{X/ℝ}(ℝ) = ℤ`.

## References

* B. Poonen, M. Stoll, *The Cassels–Tate pairing on polarized abelian varieties*, Ann. of Math.
  150 (1999), Section 2.
* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.2.
* [Stacks Project, Tag 0BD2](https://stacks.math.columbia.edu/tag/0BD2), for the norm of an
  invertible sheaf.
-/

public section

open CategoryTheory Limits Opposite TensorProduct

namespace TauCeti.AlgebraicGeometry.picardSheafPoints

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {k L : Type u} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap k L))

/-- **A line bundle representing a rational divisor class has equal pullbacks to `X_L ×_X X_L`.**
Let `L/k` be a finite field extension such that `X_L = Spec L ×_k X` is integral, universally
closed and quasi-separated over `L` and has an `L`-rational point. If a line-bundle class `M` on
`X_L` represents the restriction to `L` of a section `c` of `Pic_{X/k}(k)`, then its two
pullbacks to `X_L ×_X X_L` are equal. -/
theorem pullback_fst_eq_pullback_snd
    [IsIntegral (pullback g f)] [UniversallyClosed (pullback.fst g f)]
    [QuasiSeparated (pullback.fst g f)] (σ : Spec (.of L) ⟶ pullback g f)
    (hσ : σ ≫ pullback.fst g f = 𝟙 _) (c : picardSheafPoints f)
    (M : LineBundleClass (pullback g f))
    (hM : (relativePicardToFppfSheaf f).app (op (Over.mk g))
        (relativePicardAddPresheafMk f _ M) =
      (relativePicardFppfSheaf f).obj.map
        (Over.homMk g (Category.comp_id g) : Over.mk g ⟶ Over.mk (𝟙 _)).op c) :
    LineBundleClass.pullback
        (pullback.fst (pullback.snd g f) (pullback.snd _ f)) M =
      LineBundleClass.pullback
        (pullback.snd (pullback.snd g f) (pullback.snd _ f)) M := by
  let π := pullback.snd g f
  have : IsArtinianRing (L ⊗[k] L) := IsArtinianRing.of_finite k _
  have : Subsingleton (LineBundleClass (Spec (.of (L ⊗[k] L)))) :=
    LineBundleClass.subsingleton_spec (L ⊗[k] L)
  -- The two inclusions `Spec (L ⊗_k L) ⟶ Spec L`, as morphisms of schemes over `Spec k`.
  have hT := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct k L L)
  let j₁ := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := k)
    (A := L) (B := L)))
  let φ₁ : Over.mk (j₁ ≫ g) ⟶ Over.mk g := Over.homMk j₁
  let φ₂ : Over.mk (j₁ ≫ g) ⟶ Over.mk g := Over.homMk _ hT.w.symm
  -- Both pullbacks of `M` to `X_{L ⊗_k L}` represent the restriction of `c`.
  have hφ : φ₁ ≫ (Over.homMk g (Category.comp_id g) : Over.mk g ⟶ Over.mk (𝟙 _)) =
      φ₂ ≫ (Over.homMk g (Category.comp_id g) : Over.mk g ⟶ Over.mk (𝟙 _)) := by
    ext
    exact hT.w
  have key (x : (relativePicardFppfSheaf f).obj.obj (op (Over.mk (𝟙 (Spec (.of k)))))) :
      (relativePicardFppfSheaf f).obj.map φ₁.op ((relativePicardFppfSheaf f).obj.map
          (Over.homMk g (Category.comp_id g) : Over.mk g ⟶ Over.mk (𝟙 _)).op x) =
        (relativePicardFppfSheaf f).obj.map φ₂.op ((relativePicardFppfSheaf f).obj.map
          (Over.homMk g (Category.comp_id g) : Over.mk g ⟶ Over.mk (𝟙 _)).op x) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp, ← op_comp, ← op_comp, hφ]
  have h₁₂ := key c
  rw [← hM, relativePicardFppfSheaf_map_toFppfSheaf_mk,
    relativePicardFppfSheaf_map_toFppfSheaf_mk] at h₁₂
  -- With a rational point on `X_L`, the map `Pic(X_T) / Pic(T) → Pic_{X/k}(T)` is injective at
  -- `T = Spec (L ⊗_k L)`, and `Pic(T)` is trivial.
  have h₁₂ := relativePicardToFppfSheaf_app_map_obj_bijective_of_section f g σ hσ
    (Over.mk j₁) |>.injective h₁₂
  rw [← sub_eq_zero, ← relativePicardAddPresheafMk_div, relativePicardAddPresheafMk_eq_zero_iff]
    at h₁₂
  obtain ⟨b, hb⟩ := h₁₂
  rw [Subsingleton.elim (α := LineBundleClass (Spec (.of (L ⊗[k] L)))) b 1, map_one, eq_comm,
    div_eq_one] at hb
  -- The fibre product `X_L ×_X X_L` maps to `X_{L ⊗_k L}` compatibly with both projections.
  let u : pullback π π ⟶ Spec (.of (L ⊗[k] L)) :=
    hT.lift (pullback.fst π π ≫ pullback.fst g f) (pullback.snd π π ≫ pullback.fst g f) (by
      simp only [Category.assoc, pullback.condition, pullback.condition_assoc, π])
  let e : pullback π π ⟶ pullback (j₁ ≫ g) f :=
    pullback.lift u (pullback.fst π π ≫ π) (by
      rw [hT.lift_fst_assoc, Category.assoc, Category.assoc, pullback.condition])
  have he₁ : e ≫ ((Over.pullback f).map φ₁).left = pullback.fst π π := by
    apply pullback.hom_ext <;> simp [e, u, φ₁, π, j₁]
  have he₂ : e ≫ ((Over.pullback f).map φ₂).left = pullback.snd π π := by
    apply pullback.hom_ext <;> simp [e, u, φ₂, π, pullback.condition]
  rw [← he₁, ← he₂, ← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp, hb]

/-- **The norm of a rational divisor class.** Let `L/k` be a finite field extension such that
`X_L = Spec L ×_k X` is integral, universally closed and quasi-separated over `L` and has an
`L`-rational point, and let `π : X_L ⟶ X` be the projection. If a line-bundle class `M` on `X_L`
represents the restriction to `L` of a section `c` of `Pic_{X/k}(k)`, then the norm `Norm_π M`,
a line-bundle class on `X`, has class `[L : k] • c` in `Pic_{X/k}(k)`. -/
theorem ofLineBundleClass_norm_eq_finrank_smul
    [IsIntegral (pullback g f)] [UniversallyClosed (pullback.fst g f)]
    [QuasiSeparated (pullback.fst g f)] (σ : Spec (.of L) ⟶ pullback g f)
    (hσ : σ ≫ pullback.fst g f = 𝟙 _) (c : picardSheafPoints f)
    (M : LineBundleClass (pullback g f))
    (hM : (relativePicardToFppfSheaf f).app (op (Over.mk g))
        (relativePicardAddPresheafMk f _ M) =
      (relativePicardFppfSheaf f).obj.map
        (Over.homMk g (Category.comp_id g) : Over.mk g ⟶ Over.mk (𝟙 _)).op c) :
    ofLineBundleClass f (.ofMul (LineBundleClass.norm (pullback.snd g f) M)) =
      Module.finrank k L • c := by
  -- `π^* Norm_π M = M ^ [L : k]` on `X_L`, since `M` has equal pullbacks to `X_L ×_X X_L`.
  have hnorm := LineBundleClass.pullback_norm_of_isPullback_specMap
    (IsPullback.of_hasPullback g f) M
    (pullback_fst_eq_pullback_snd f σ hσ c M hM)
  -- Restriction along the fppf cover `Spec L ⟶ Spec k` is injective on sections of the sheaf.
  have hsep := Presieve.isSeparatedFor_singleton.mp
    ((((relativePicardFppfSheaf f).isSheaf_obj_comp (forget _)).isSheafFor _
      (Scheme.generate_singleton_mem_fppfTopology_over_homMk_of_isFinite g
        (Category.comp_id g))).isSeparatedFor)
  apply hsep
  -- The restriction maps of the sheaf composed with the forgetful functor are those of the sheaf.
  change (relativePicardFppfSheaf f).obj.map
      (Over.homMk g (Category.comp_id g) : Over.mk g ⟶ Over.mk (𝟙 _)).op _ =
    (relativePicardFppfSheaf f).obj.map
      (Over.homMk g (Category.comp_id g) : Over.mk g ⟶ Over.mk (𝟙 _)).op _
  rw [map_ofLineBundleClass, toMul_ofMul]
  refine Eq.trans ?_ (map_nsmul (ConcreteCategory.hom ((relativePicardFppfSheaf f).obj.map
    (Over.homMk g (Category.comp_id g) : Over.mk g ⟶ Over.mk (𝟙 _)).op)) _ c).symm
  refine Eq.trans ?_ (congrArg (Module.finrank k L • ·) hM)
  rw [← map_nsmul, ← relativePicardAddPresheafMk_pow, ← hnorm]
  -- The two sides differ only by `(unop (op (Over.mk g))).hom = g`, which holds by definition;
  -- rewriting it would change the type of the line-bundle class.
  rfl

/-- **The cokernel of `Pic(X) → Pic_{X/k}(k)` is killed by `[L : k]`.** If `X` acquires a rational
point over a finite field extension `L/k`, with `X_L` integral, universally closed and
quasi-separated over `L`, then for every `k`-rational divisor class `c ∈ Pic_{X/k}(k)`, the
multiple `[L : k] • c` is the class of a line bundle on `X`. -/
theorem finrank_smul_mem_range_ofLineBundleClass
    [IsIntegral (pullback g f)] [UniversallyClosed (pullback.fst g f)]
    [QuasiSeparated (pullback.fst g f)] (σ : Spec (.of L) ⟶ pullback g f)
    (hσ : σ ≫ pullback.fst g f = 𝟙 _) (c : picardSheafPoints f) :
    Module.finrank k L • c ∈ (ofLineBundleClass f).range := by
  -- Over `L` the class `c` is represented by a line bundle on `X_L`.
  let c' : Multiplicative ((relativePicardFppfSheaf f).obj.obj (op (Over.mk g))) :=
    .ofAdd ((relativePicardFppfSheaf f).obj.map
      (Over.homMk g (Category.comp_id g) : Over.mk g ⟶ Over.mk (𝟙 _)).op c)
  exact ⟨_, ofLineBundleClass_norm_eq_finrank_smul f σ hσ c _
    (relativePicardToFppfSheaf_app_mk_relativePicardFppfSheafObjMulEquivOfSection f _ σ hσ c')⟩

/-- **The residue degree of a point kills the cokernel of `Pic(X) → Pic_{X/k}(k)`.** Let `X` be
universally closed, quasi-separated and geometrically integral over `k`, for instance proper and
geometrically integral, and let `x` be a point of `X`. Then for every
`k`-rational divisor class `c ∈ Pic_{X/k}(k)`, the multiple `[κ(x) : k] • c` is the class of a
line bundle on `X`, the norm of a line bundle on `X_{κ(x)}`, where `X` acquires a rational point.
The residue degree is `0` when `κ(x)` is infinite over `k`. -/
theorem residueDegree_smul_mem_range_ofLineBundleClass [UniversallyClosed f] [QuasiSeparated f]
    [GeometricallyIntegral f] (x : X) (c : picardSheafPoints f) :
    f.residueDegree x • c ∈ (ofLineBundleClass f).range := by
  let : X.Over (Spec (.of k)) := ⟨f⟩
  by_cases h : f.residueDegree x = 0
  · rw [h, zero_smul]
    exact zero_mem _
  -- Over the residue field `κ(x)`, finite over `k`, the point `x` is a rational point of `X_κ(x)`.
  have hx : f.residueDegree x = Module.finrank k (X.residueField x) :=
    X.residueDegree_over_eq_finrank x
  have : FiniteDimensional k (X.residueField x) := Module.finite_of_finrank_pos (by omega)
  have hg : X.fromSpecResidueField x ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k (X.residueField x))) :=
    X.fromSpecResidueField_comp_over (k := k) x
  rw [hx]
  exact finrank_smul_mem_range_ofLineBundleClass (L := X.residueField x) f
    (pullback.lift (𝟙 _) (X.fromSpecResidueField x) (by rw [Category.id_comp, hg]))
    (pullback.lift_fst _ _ _) c

/-- **Rational points over extensions of coprime degrees.** If `X` acquires rational points over
two finite field extensions `L₁/k` and `L₂/k` of coprime degrees, with each `X_{Lᵢ}` integral,
universally closed and quasi-separated over `Lᵢ`, then every `k`-rational divisor class
`c ∈ Pic_{X/k}(k)` is the class of a line bundle on `X`. -/
theorem ofLineBundleClass_surjective_of_coprime {L₁ L₂ : Type u} [Field L₁] [Field L₂]
    [Algebra k L₁] [Algebra k L₂] [FiniteDimensional k L₁] [FiniteDimensional k L₂]
    [IsIntegral (pullback (Spec.map (CommRingCat.ofHom (algebraMap k L₁))) f)]
    [UniversallyClosed (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k L₁))) f)]
    [QuasiSeparated (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k L₁))) f)]
    [IsIntegral (pullback (Spec.map (CommRingCat.ofHom (algebraMap k L₂))) f)]
    [UniversallyClosed (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k L₂))) f)]
    [QuasiSeparated (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k L₂))) f)]
    (σ₁ : Spec (.of L₁) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap k L₁))) f)
    (hσ₁ : σ₁ ≫ pullback.fst _ f = 𝟙 _)
    (σ₂ : Spec (.of L₂) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap k L₂))) f)
    (hσ₂ : σ₂ ≫ pullback.fst _ f = 𝟙 _)
    (h : (Module.finrank k L₁).Coprime (Module.finrank k L₂)) :
    Function.Surjective (ofLineBundleClass f) := by
  intro c
  rw [← AddMonoidHom.mem_range]
  refine (Nat.isCoprime_iff_coprime.mpr h).mem_of_zsmul_mem ?_ ?_ <;> rw [natCast_zsmul]
  exacts [finrank_smul_mem_range_ofLineBundleClass f σ₁ hσ₁ c,
    finrank_smul_mem_range_ofLineBundleClass f σ₂ hσ₂ c]

end

end TauCeti.AlgebraicGeometry.picardSheafPoints
