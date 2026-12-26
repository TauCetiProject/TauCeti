/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
public import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidity
public import TauCeti.AlgebraicGeometry.Sites.FppfAlgClosed
import TauCeti.AlgebraicGeometry.PicardFunctor.BaseChange
import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Sheaf
import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.CategoryTheory.Sites.LocallyBijective

/-!
# The points of the relative Picard sheaf over the base

For a morphism of schemes `f : X ⟶ S`, the group `Pic_{X/S}(S)` of sections of the relative Picard
fppf sheaf over `S` itself (`TauCeti.AlgebraicGeometry.picardSheafPoints`) receives a homomorphism
from the Picard group of `X` (`TauCeti.AlgebraicGeometry.picardSheafPoints.ofLineBundleClass`),
sending a line bundle to its class.

When `S = Spec k` and `X` is a curve without a rational point, this homomorphism need not be
surjective: an element of `Pic_{X/k}(k)` is a line-bundle class given only fppf-locally on
`Spec k`, which need not come from a line bundle on `X`. For the pointless real conic,
`Pic(X) = 2ℤ` while `Pic_{X/ℝ}(ℝ) = ℤ`. When `X` is a smooth proper geometrically integral curve
over `k`, the elements of `Pic_{X/k}(k)` are the `k`-rational divisor classes of `X`
(Poonen–Stoll, Section 2); this file proves no such divisor comparison.

The homomorphism is injective for an integral scheme universally closed and quasi-separated over
a field (`TauCeti.AlgebraicGeometry.picardSheafPoints.ofLineBundleClass_injective`), so `Pic(X)`
is a subgroup of the `k`-points `Pic_{X/k}(k)` of the relative Picard sheaf. An element of
`Pic(X)` that vanishes in `Pic_{X/k}(k)` is trivial on some fppf cover of `Spec k`, hence on
`X_K` for a field `K` over a point of the cover; and under these hypotheses, a line bundle that
becomes trivial after a field extension is trivial
(`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_injective`). The scheme need not be smooth
or geometrically integral, and no dimension bound or cohomological finiteness assumption is
needed.

A rational point removes the obstruction to surjectivity. If the fibre `X_k = Spec k ×_S X` over a
field-valued point `Spec k ⟶ S` is integral, universally closed and quasi-separated over `k` and has
a `k`-rational point, then the `k`-valued sections of the relative Picard sheaf are exactly the
line-bundle classes on `X_k`
(`TauCeti.AlgebraicGeometry.relativePicardFppfSheafObjMulEquivOfSection`). Indeed the rational point
rigidifies line bundles on every base change of `X_k`, so the relative Picard presheaf of
`X_k ⟶ Spec k` is already an fppf sheaf
(`TauCeti.AlgebraicGeometry.isIso_relativePicardToFppfSheaf_of_hasTrivialRigidifiedAutomorphisms`),
and the relative Picard sheaf of `X_k` over `k` is that of `X` over `S` restricted to schemes over
`Spec k` (`TauCeti.AlgebraicGeometry.relativePicardFppfSheafBaseChangeIso`). For the same reason,
`Pic(T ×_S X) / Pic(T) → Pic_{X/S}(T)` is bijective for every scheme `T` over `Spec k`, not only
for `T = Spec k`
(`TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf_app_map_obj_bijective_of_section`).

## Main declarations

* `TauCeti.AlgebraicGeometry.picardSheafPoints`: the group `Pic_{X/S}(S)`;
* `TauCeti.AlgebraicGeometry.picardSheafPoints.ofLineBundleClass`: the homomorphism
  `Pic(X) → Pic_{X/S}(S)`;
* `TauCeti.AlgebraicGeometry.picardSheafPoints.ofLineBundleClass_injective`: it is injective
  for an integral scheme universally closed and quasi-separated over a field;
* `TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf_app_injective`: more generally, at a
  field-valued point `Spec k ⟶ S` whose fibre is integral, universally closed and
  quasi-separated over `k`, the map `Pic(X_k) / Pic(Spec k) → Pic_{X/S}(Spec k)` is injective;
* `TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf_app_bijective_of_section`: it is bijective
  when moreover the fibre has a `k`-rational point;
* `TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf_app_map_obj_bijective_of_section`: in that
  case `Pic(T ×_S X) / Pic(T) → Pic_{X/S}(T)` is bijective for every scheme `T` over `Spec k`; this
  holds over any `g : S' ⟶ S` whose base change has a section with trivial rigidified
  automorphisms
  (`relativePicardToFppfSheaf_app_map_obj_bijective_of_hasTrivialRigidifiedAutomorphisms`);
* `TauCeti.AlgebraicGeometry.relativePicardFppfSheafObjMulEquivOfSection`: in that case
  `Pic_{X/S}(Spec k)` is the Picard group `Pic(X_k)` of the fibre;
* `TauCeti.AlgebraicGeometry.relativePicardToFppfSheaf_app_bijective_of_isAlgClosed`: at a
  geometric point `Spec K ⟶ S`, with `K` algebraically closed, this map is bijective for every
  `f`, since every fppf cover of `Spec K` splits; so every section of `Pic_{X/S}` over `Spec K` is
  the class of a line bundle on the fibre
  (`TauCeti.AlgebraicGeometry.exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed`).

## References

* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.2.
* B. Poonen, M. Stoll, *The Cassels–Tate pairing on polarized abelian varieties*, Ann. of Math.
  150 (1999), Section 2.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- The group `Pic_{X/S}(S)` of sections over `S` of the relative Picard fppf sheaf of
`f : X ⟶ S`. For `S = Spec k` these are the `k`-points `Pic_{X/k}(k)` of the relative Picard
sheaf, which need not be classes of line bundles on `X` when `X` has no rational point; for a
smooth proper geometrically integral curve over `k` they are its `k`-rational divisor classes. -/
-- Exposed so that the sections of the relative Picard sheaf over `S` are its elements.
@[expose]
def picardSheafPoints : AddCommGrpCat.{u + 1} :=
  (relativePicardFppfSheaf f).obj.obj (op (Over.mk (𝟙 S)))

/-- The points are the sections of the relative Picard fppf sheaf over the identity of the base. -/
lemma picardSheafPoints_eq :
    picardSheafPoints f = (relativePicardFppfSheaf f).obj.obj (op (Over.mk (𝟙 S))) := rfl

/-- If a represented section of the relative Picard presheaf over `T` vanishes in the relative
Picard sheaf, then for every point `t` of `T` there are a field `K` and a `K`-point
`ψ : Spec K ⟶ T` through `t` over which its line-bundle class becomes trivial on the fibre
`Spec K ×_S X`. -/
theorem exists_pullback_eq_one_of_relativePicardToFppfSheaf_eq_zero {T : (Over S)ᵒᵖ}
    {a : LineBundleClass (pullback T.unop.hom f)}
    (ha : (relativePicardToFppfSheaf f).app T (relativePicardAddPresheafMk f T a) = 0)
    (t : T.unop.left) :
    ∃ (K : Type u) (_ : Field K) (ψ : Spec (.of K) ⟶ T.unop.left),
      t ∈ Set.range ψ ∧ LineBundleClass.pullback
        ((Over.pullback f).map (Over.homMk ψ : Over.mk (ψ ≫ T.unop.hom) ⟶ T.unop)).left a = 1 := by
  -- The represented section vanishes on an fppf covering sieve of `T`.
  have hc := Presheaf.equalizerSieve_mem (Scheme.fppfTopology.over S)
    (relativePicardToFppfSheaf f) (relativePicardAddPresheafMk f T a) 0 (by rwa [map_zero])
  rw [GrothendieckTopology.mem_over_iff] at hc
  -- Some member `g : U ⟶ T` of this fppf covering sieve has a point `u` over `t`; pass to the
  -- residue field of `u`.
  obtain ⟨U, g, hg, u, hu⟩ := Scheme.exists_mem_range_of_mem_fppfTopology hc t
  let ψ : Spec (.of (U.residueField u)) ⟶ T.unop.left := U.fromSpecResidueField u ≫ g
  have hψ : (Sieve.overEquiv T.unop (Presheaf.equalizerSieve
      (relativePicardAddPresheafMk f T a) 0)) ψ :=
    Sieve.downward_closed _ hg _
  rw [Sieve.overEquiv_iff, Presheaf.equalizerSieve_apply, map_zero,
    relativePicardAddPresheaf_map_mk, relativePicardAddPresheafMk_eq_zero_iff] at hψ
  obtain ⟨p⟩ : Nonempty (Spec (U.residueField u)) := inferInstance
  have hψt : ψ p = t := by
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    exact hu
  refine ⟨_, inferInstance, ψ, ⟨_, hψt⟩, ?_⟩
  -- Every line bundle on the spectrum of a field is trivial, so the class on the fibre is trivial.
  obtain ⟨b, hb⟩ := hψ
  rw [Subsingleton.elim (α := LineBundleClass (Spec (.of (U.residueField u)))) b 1, map_one] at hb
  exact hb.symm

/-- **Field-valued points of the relative Picard sheaf.** If `g : Spec k ⟶ S` is a point of `S`
with values in a field and the fibre `X_k = Spec k ×_S X` is integral, universally closed and
quasi-separated over `k`, then the canonical map `Pic(X_k) / Pic(Spec k) → Pic_{X/S}(Spec k)` is
injective. -/
theorem relativePicardToFppfSheaf_app_injective {k : Type u} [Field k] (g : Spec (.of k) ⟶ S)
    [IsIntegral (pullback g f)] [UniversallyClosed (pullback.fst g f)]
    [QuasiSeparated (pullback.fst g f)] :
    Function.Injective ((relativePicardToFppfSheaf f).app (op (Over.mk g))) := by
  rw [injective_iff_map_eq_zero ((relativePicardToFppfSheaf f).app (op (Over.mk g))).hom]
  intro x hx
  obtain ⟨a, rfl⟩ := relativePicardAddPresheafMk_surjective f _ x
  -- `a` becomes trivial on the fibre over some `K`-point of `Spec k`, a base change of `X_k`.
  obtain ⟨s⟩ : Nonempty (Spec (.of k)) := inferInstance
  obtain ⟨K, _, ψ, -, hψ⟩ := exists_pullback_eq_one_of_relativePicardToFppfSheaf_eq_zero f hx s
  have H := Over.isPullback_pullback_map_left f
    (Over.homMk ψ : Over.mk (ψ ≫ g) ⟶ Over.mk g)
  have ha : a = 1 := LineBundleClass.pullback_injective (X := pullback g f)
    (fX := pullback.fst g f) (T := Spec (.of K)) H (by rw [hψ, LineBundleClass.pullback_one])
  rw [ha, relativePicardAddPresheafMk_one]

/-- The comparison from the degree-zero relative Picard presheaf to its fppf sheaf
is injective at field-valued points of a smooth proper geometrically connected curve family. -/
theorem relativePicardDegreeZeroToFppfSheaf_app_injective [IsProper f]
    [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    {k : Type u} [Field k] (g : Spec (.of k) ⟶ S) :
    Function.Injective ((relativePicardDegreeZeroToFppfSheaf f).app (op (Over.mk g))) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  exact relativePicardDegreeZeroToFppfSheaf_app_injective_of_injective f
    (relativePicardToFppfSheaf_app_injective f g)

/-- **Test schemes over a base change with trivial rigidified automorphisms.** Let `g : S' ⟶ S`
and let `σ` be a section of the base change `X' = S' ×_S X ⟶ S'` along which line bundles on every
base change of `X'` have no nontrivial rigidified automorphisms. Then for every scheme `T` over
`S'`, viewed over `S` through `g`, the canonical map `Pic(T ×_S X) / Pic(T) → Pic_{X/S}(T)` is
bijective. -/
theorem relativePicardToFppfSheaf_app_map_obj_bijective_of_hasTrivialRigidifiedAutomorphisms
    {S' : Scheme.{u}} (g : S' ⟶ S) (σ : S' ⟶ pullback g f) (hσ : σ ≫ pullback.fst g f = 𝟙 _)
    (hRigid : HasTrivialRigidifiedAutomorphisms (pullback.fst g f) σ hσ) (T : Over S') :
    Function.Bijective ((relativePicardToFppfSheaf f).app (op ((Over.map g).obj T))) := by
  -- Rigidified along `σ`, the relative Picard presheaf of `X' ⟶ S'` is an fppf sheaf.
  have := isIso_relativePicardToFppfSheaf_of_hasTrivialRigidifiedAutomorphisms
    (pullback.fst g f) σ hσ hRigid
  -- Up to the base change isomorphisms of the presheaves and of the sheaves, the map at `T` is
  -- the sheafification map of `X' ⟶ S'` at `T`, which is an isomorphism.
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (relativePicardToFppfSheaf_comp_baseChangeIso_hom f g) (op T))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerLeft_app] at h
  refine (Function.Bijective.of_comp_iff _ (ConcreteCategory.bijective_of_isIso
    ((relativePicardAddPresheafBaseChangeIso f g).hom.app (op T)))).mp ?_
  have key : (relativePicardToFppfSheaf f).app (op ((Over.map g).obj T)) ∘
      (relativePicardAddPresheafBaseChangeIso f g).hom.app (op T) =
      (relativePicardFppfSheafBaseChangeIso f g).hom.hom.app (op T) ∘
        (relativePicardToFppfSheaf (pullback.fst g f)).app (op T) :=
    funext fun x ↦ (h x).symm
  rw [key]
  exact (ConcreteCategory.bijective_of_isIso _).comp (ConcreteCategory.bijective_of_isIso _)

section RationalPoint

variable {k : Type u} [Field k] (g : Spec (.of k) ⟶ S) [IsIntegral (pullback g f)]
  [UniversallyClosed (pullback.fst g f)] [QuasiSeparated (pullback.fst g f)]
  (σ : Spec (.of k) ⟶ pullback g f) (hσ : σ ≫ pullback.fst g f = 𝟙 _)

include hσ in
/-- **Test schemes over a field-valued point with a rational point.** Let `g : Spec k ⟶ S` be a
point of `S` with values in a field whose fibre `X_k = Spec k ×_S X` is integral, universally
closed and quasi-separated over `k` and has a `k`-rational point `σ`. Then for every scheme `T`
over `Spec k`, viewed over `S` through `g`, the canonical map
`Pic(T ×_S X) / Pic(T) → Pic_{X/S}(T)` is bijective. In particular two line bundles on `T ×_S X`
with the same section of `Pic_{X/S}` over `T` differ by a line bundle pulled back from `T`. -/
theorem relativePicardToFppfSheaf_app_map_obj_bijective_of_section (T : Over (Spec (.of k))) :
    Function.Bijective ((relativePicardToFppfSheaf f).app (op ((Over.map g).obj T))) :=
  relativePicardToFppfSheaf_app_map_obj_bijective_of_hasTrivialRigidifiedAutomorphisms f g σ hσ
    (hasTrivialRigidifiedAutomorphisms_of_universallyClosed _ σ hσ) T

include hσ in
/-- **Field-valued points of the relative Picard sheaf, with a rational point.** If
`g : Spec k ⟶ S` is a point of `S` with values in a field whose fibre `X_k = Spec k ×_S X` is
integral, universally closed and quasi-separated over `k` and has a `k`-rational point `σ`, then
the canonical map `Pic(X_k) / Pic(Spec k) → Pic_{X/S}(Spec k)` is bijective. Without the rational
point it need not be surjective: for the pointless real conic, `Pic(X) = 2ℤ` while
`Pic_{X/ℝ}(ℝ) = ℤ`. -/
theorem relativePicardToFppfSheaf_app_bijective_of_section :
    Function.Bijective ((relativePicardToFppfSheaf f).app (op (Over.mk g))) := by
  have h := relativePicardToFppfSheaf_app_map_obj_bijective_of_section f g σ hσ
    (Over.mk (𝟙 _))
  have e : (Over.map g).obj (Over.mk (𝟙 (Spec (.of k)))) = Over.mk g :=
    congrArg Over.mk (Category.id_comp g)
  rwa [e] at h

/-- **The relative Picard sheaf at a field-valued point with a rational point.** If
`g : Spec k ⟶ S` is a point of `S` with values in a field whose fibre `X_k = Spec k ×_S X` is
integral, universally closed and quasi-separated over `k` and has a `k`-rational point `σ`, then
the sections of the relative Picard fppf sheaf of `X` over `g`, written multiplicatively, form the
Picard group of `X_k`. The inverse sends a line-bundle class to its section
(`relativePicardFppfSheafObjMulEquivOfSection_symm_apply`). -/
def relativePicardFppfSheafObjMulEquivOfSection :
    Multiplicative ((relativePicardFppfSheaf f).obj.obj (op (Over.mk g))) ≃*
      LineBundleClass (pullback g f) :=
  have : Subsingleton (LineBundleClass (op (Over.mk g)).unop.left) :=
    inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of k))))
  -- The sheafification map at `g`, read on `Pic(X_k) / Pic(Spec k)` written additively, is
  -- bijective; invert it and identify `Pic(X_k) / Pic(Spec k)` with `Pic(X_k)`.
  let e : Additive ((relativePicardPresheaf f).obj (op (Over.mk g))) ≃+
      (relativePicardFppfSheaf f).obj.obj (op (Over.mk g)) :=
    ((eqToIso (relativePicardAddPresheaf_eq f).symm).app _).addCommGroupIsoToAddEquiv.trans
      (AddEquiv.ofBijective ((relativePicardToFppfSheaf f).app (op (Over.mk g))).hom
        (relativePicardToFppfSheaf_app_bijective_of_section f g σ hσ))
  e.toMultiplicative.symm.trans ((MulEquiv.multiplicativeAdditive _).trans
    (relativePicardPresheafObjMulEquiv f (op (Over.mk g))))

/-- The inverse of `relativePicardFppfSheafObjMulEquivOfSection` sends a line-bundle class on
`X_k` to the image of the section it represents under the canonical map to the sheafification. -/
@[simp]
lemma relativePicardFppfSheafObjMulEquivOfSection_symm_apply (a : LineBundleClass (pullback g f)) :
    (relativePicardFppfSheafObjMulEquivOfSection f g σ hσ).symm a =
      Multiplicative.ofAdd ((relativePicardToFppfSheaf f).app (op (Over.mk g))
        (relativePicardAddPresheafMk f (op (Over.mk g)) a)) := by
  have : Subsingleton (LineBundleClass (op (Over.mk g)).unop.left) :=
    inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of k))))
  rw [relativePicardAddPresheafMk_eq]
  simp only [relativePicardFppfSheafObjMulEquivOfSection, MulEquiv.symm_trans_apply]
  rw [relativePicardPresheafObjMulEquiv_symm_apply]
  -- Both sides apply the same additive maps to the class of `a`.
  rfl

/-- `relativePicardFppfSheafObjMulEquivOfSection` sends a section of the relative Picard sheaf
over `g` to a line-bundle class on `X_k` whose image under the canonical map to the sheafification
is that section. -/
@[simp]
lemma relativePicardToFppfSheaf_app_mk_relativePicardFppfSheafObjMulEquivOfSection
    (s : Multiplicative ((relativePicardFppfSheaf f).obj.obj (op (Over.mk g)))) :
    (relativePicardToFppfSheaf f).app (op (Over.mk g)) (relativePicardAddPresheafMk f
        (op (Over.mk g)) (relativePicardFppfSheafObjMulEquivOfSection f g σ hσ s)) = s.toAdd := by
  refine Multiplicative.ofAdd.injective ?_
  rw [← relativePicardFppfSheafObjMulEquivOfSection_symm_apply f g σ hσ, MulEquiv.symm_apply_apply,
    ofAdd_toAdd]

/-- `relativePicardFppfSheafObjMulEquivOfSection` does not depend on the rational point: its
inverse sends a line-bundle class to the section it represents. -/
lemma relativePicardFppfSheafObjMulEquivOfSection_eq (σ' : Spec (.of k) ⟶ pullback g f)
    (hσ' : σ' ≫ pullback.fst g f = 𝟙 _) :
    relativePicardFppfSheafObjMulEquivOfSection f g σ hσ =
      relativePicardFppfSheafObjMulEquivOfSection f g σ' hσ' :=
  MulEquiv.symm_bijective.injective (MulEquiv.ext fun a ↦ by
    simp only [relativePicardFppfSheafObjMulEquivOfSection_symm_apply])

/-- **Restriction to a field extension is pullback of line-bundle classes.** Let `φ` be a
morphism over `S` from a second field-valued point `g' : Spec K ⟶ S` to `g`, both with fibres
integral, universally closed and quasi-separated over the field and with a rational point. Under
`relativePicardFppfSheafObjMulEquivOfSection` at `g'` and at `g`, restriction of sections of the
relative Picard sheaf along `φ` is pullback of line-bundle classes along the induced morphism of
fibres `X_K ⟶ X_k`. -/
lemma relativePicardFppfSheafObjMulEquivOfSection_map {K : Type u} [Field K]
    {g' : Spec (.of K) ⟶ S} [IsIntegral (pullback g' f)] [UniversallyClosed (pullback.fst g' f)]
    [QuasiSeparated (pullback.fst g' f)] (σ' : Spec (.of K) ⟶ pullback g' f)
    (hσ' : σ' ≫ pullback.fst g' f = 𝟙 _) (φ : Over.mk g' ⟶ Over.mk g)
    (x : Multiplicative ((relativePicardFppfSheaf f).obj.obj (op (Over.mk g)))) :
    relativePicardFppfSheafObjMulEquivOfSection f g' σ' hσ'
        (.ofAdd ((relativePicardFppfSheaf f).obj.map φ.op x.toAdd)) =
      LineBundleClass.pullback ((Over.pullback f).map φ).left
        (relativePicardFppfSheafObjMulEquivOfSection f g σ hσ x) := by
  conv_lhs => rw [← relativePicardToFppfSheaf_app_mk_relativePicardFppfSheafObjMulEquivOfSection
    f g σ hσ x]
  rw [relativePicardFppfSheaf_map_toFppfSheaf_mk,
    ← relativePicardFppfSheafObjMulEquivOfSection_symm_apply f g' σ' hσ',
    MulEquiv.apply_symm_apply]

end RationalPoint

section GeometricPoint

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- **The relative Picard sheaf at a geometric point.** For a morphism `g : Spec K ⟶ S` from the
spectrum of an algebraically closed field, the map
`Pic(X_K) / Pic(Spec K) → Pic_{X/S}(Spec K)` to the relative Picard fppf sheaf is bijective, since
every fppf cover of `Spec K` splits. -/
theorem relativePicardToFppfSheaf_app_bijective_of_isAlgClosed (g : Spec (.of K) ⟶ S) :
    Function.Bijective ((relativePicardToFppfSheaf f).app (op (Over.mk g))) := by
  have hg := Scheme.eq_top_of_mem_fppfTopology_over_of_isAlgClosed K g
  have := (Presheaf.isLocallySurjective_iff_whisker_forget (Scheme.fppfTopology.over S)
    (relativePicardToFppfSheaf f)).1 inferInstance
  exact ⟨Presheaf.injective_app_of_isLocallyInjective (Scheme.fppfTopology.over S)
      (Functor.whiskerRight (relativePicardToFppfSheaf f) (forget _)) hg,
    Presheaf.surjective_app_of_isLocallySurjective (Scheme.fppfTopology.over S)
      (Functor.whiskerRight (relativePicardToFppfSheaf f) (forget _)) hg⟩

/-- Over a geometric point `g : Spec K ⟶ S`, every section of the relative Picard fppf sheaf is
the class of a line bundle on the fibre `Spec K ×_S X`. -/
theorem exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed (g : Spec (.of K) ⟶ S)
    (σ : (relativePicardFppfSheaf f).obj.obj (op (Over.mk g))) :
    ∃ a : LineBundleClass (pullback g f),
      (relativePicardToFppfSheaf f).app (op (Over.mk g))
        (relativePicardAddPresheafMk f (op (Over.mk g)) a) = σ := by
  obtain ⟨c, rfl⟩ := (relativePicardToFppfSheaf_app_bijective_of_isAlgClosed f g).2 σ
  obtain ⟨a, rfl⟩ := relativePicardAddPresheafMk_surjective f _ c
  exact ⟨a, rfl⟩

end GeometricPoint

namespace picardSheafPoints

/-- The homomorphism `Pic(X) → Pic_{X/S}(S)` sending the class of a line bundle on `X` to its
section of the relative Picard sheaf. It is the image of the class on `X ≅ S ×_S X` in
`Pic(X) / Pic(S)`, followed by the canonical map to the sheafification. -/
def ofLineBundleClass : Additive (LineBundleClass X) →+ picardSheafPoints f :=
  ((relativePicardToFppfSheaf f).app (op (Over.mk (𝟙 S)))).hom.comp <|
    AddMonoidHom.mk'
      (fun a ↦ relativePicardAddPresheafMk f _
        (LineBundleClass.pullback (pullback.snd (𝟙 S) f) a.toMul))
      fun a b ↦ by rw [toMul_add, LineBundleClass.pullback_mul, relativePicardAddPresheafMk_mul]

/-- The section of the relative Picard sheaf attached to a line-bundle class on `X` is the image
of its pullback to `S ×_S X` under the canonical map to the sheafification. -/
lemma ofLineBundleClass_apply (a : Additive (LineBundleClass X)) :
    ofLineBundleClass f a = (relativePicardToFppfSheaf f).app (op (Over.mk (𝟙 S)))
      (relativePicardAddPresheafMk f (op (Over.mk (𝟙 S)))
        (LineBundleClass.pullback (pullback.snd (𝟙 S) f) a.toMul)) :=
  (rfl)

/-- Line-bundle classes pulled back from the base vanish in the relative Picard sheaf. -/
@[simp]
lemma ofLineBundleClass_pullback (b : LineBundleClass S) :
    ofLineBundleClass f (Additive.ofMul (LineBundleClass.pullback f b)) = 0 := by
  rw [ofLineBundleClass_apply, toMul_ofMul, LineBundleClass.pullback_comp, ← pullback.condition,
    ← LineBundleClass.pullback_comp, LineBundleClass.pullback_id]
  exact (congrArg ((relativePicardToFppfSheaf f).app (op (Over.mk (𝟙 S))))
    (relativePicardAddPresheafMk_pullback_fst f (op (Over.mk (𝟙 S))) b)).trans (map_zero _)

/-- Restricting the section attached to a line bundle on `X` to `T` gives the class of its
pullback to `X_T = T ×_S X`. -/
lemma map_ofLineBundleClass {T : (Over S)ᵒᵖ} (φ : op (Over.mk (𝟙 S)) ⟶ T)
    (a : Additive (LineBundleClass X)) :
    (relativePicardFppfSheaf f).obj.map φ (ofLineBundleClass f a) =
      (relativePicardToFppfSheaf f).app T
        (relativePicardAddPresheafMk f T
          (LineBundleClass.pullback (pullback.snd T.unop.hom f) a.toMul)) := by
  rw [ofLineBundleClass_apply, ← ConcreteCategory.comp_apply,
    ← (relativePicardToFppfSheaf f).naturality, ConcreteCategory.comp_apply,
    relativePicardAddPresheaf_map_mk, LineBundleClass.pullback_comp]
  simp only [Over.Hom.left, Over.pullback_map_left]
  apply congrArg ((relativePicardToFppfSheaf f).app T)
  apply congrArg (relativePicardAddPresheafMk f T)
  exact congrArg (LineBundleClass.pullback · a.toMul) (pullback.lift_snd _ _ _)

/-- If the class of a line bundle on `X` vanishes in `Pic_{X/S}(S)`, then for every point of `S`
there are a field `K` and a `K`-point `ψ : Spec K ⟶ S` through it over which the line bundle
becomes trivial on the fibre `Spec K ×_S X`. -/
theorem exists_pullback_eq_one_of_ofLineBundleClass_eq_zero {a : LineBundleClass X}
    (ha : ofLineBundleClass f (Additive.ofMul a) = 0) (s : S) :
    ∃ (K : Type u) (_ : Field K) (ψ : Spec (.of K) ⟶ S),
      s ∈ Set.range ψ ∧ LineBundleClass.pullback (pullback.snd ψ f) a = 1 := by
  rw [ofLineBundleClass_apply, toMul_ofMul] at ha
  obtain ⟨K, _, (ψ : Spec (.of K) ⟶ S), hs, hψ⟩ :=
    exists_pullback_eq_one_of_relativePicardToFppfSheaf_eq_zero f ha s
  refine ⟨K, inferInstance, ψ, hs, ?_⟩
  have key : LineBundleClass.pullback (pullback.snd (ψ ≫ 𝟙 S) f) a = 1 := by
    rw [← hψ, LineBundleClass.pullback_comp]
    simp only [Over.Hom.left, Over.pullback_map_left]
    exact congrArg (LineBundleClass.pullback · a) (pullback.lift_snd _ _ _).symm
  rwa [Category.comp_id] at key

/-- **The Picard group embeds in the `k`-points of the relative Picard sheaf.** For an integral
scheme `X` universally closed and quasi-separated over a field `k` (for instance proper), the
homomorphism `Pic(X) → Pic_{X/k}(k)` is injective, even without a rational point. No dimension
bound or cohomological finiteness assumption is needed; the map need not be surjective. -/
theorem ofLineBundleClass_injective {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    [IsIntegral X] [UniversallyClosed f] [QuasiSeparated f] :
    Function.Injective (ofLineBundleClass f) := by
  rw [injective_iff_map_eq_zero, Additive.forall]
  intro a ha
  -- `a` becomes trivial on the fibre over some `K`-point of `Spec k`, a base change of `X`.
  obtain ⟨s⟩ : Nonempty (Spec (.of k)) := inferInstance
  obtain ⟨K, _, ψ, -, hψ⟩ := exists_pullback_eq_one_of_ofLineBundleClass_eq_zero _ ha s
  rw [ofMul_eq_zero]
  exact LineBundleClass.pullback_injective (IsPullback.of_hasPullback ψ f).flip
    (by rw [hψ, LineBundleClass.pullback_one])

end picardSheafPoints

end

end TauCeti.AlgebraicGeometry
