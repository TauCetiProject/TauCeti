/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Trivial
public import TauCeti.AlgebraicGeometry.Fibers.FieldTower
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.Hom.Basic
public import TauCeti.AlgebraicGeometry.Modules.Dual
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Fibers.BaseChange
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Line bundles under extension of the base field

Let `X` be an integral scheme universally closed and quasi-separated over a field `k`
(for instance a proper integral scheme), and let `K / k` be a field extension, with
`X_K = X ×_k K`. Pulling line bundles back along `X_K ⟶ X` is injective on line-bundle classes
(`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_injective`): a line bundle on `X` that
becomes trivial over `K` is already trivial over `k`. More generally, the same holds for the base
change `X ×_k T` along any nonempty `k`-scheme `T`, by passing to the residue field of a point
of `T`.

Over a field extension, flat base change in degree zero gives nonzero global sections of both
the line bundle and its dual. Their composition is a nonzero global function, hence a unit
because `Γ(X, 𝒪_X)` is a field. The resulting isomorphism trivializes the line bundle. No
dimension bound or cohomological finiteness assumption is needed.

The scheme need not be smooth, geometrically integral or have a rational point, and `X_K` need
not be reduced or irreducible. Without universal closedness the statement fails: the Picard group
of the affine real conic `x² + y² = 1` has order two, while its base change to `ℂ` is `𝔾_m`,
whose Picard group is trivial.

This gives the injectivity of `Pic(X)` into the `k`-points of the relative Picard sheaf,
in particular for curves without rational points. Along a tower of field extensions `k → L → K`
over a point `g : Spec k ⟶ S` of the base of `f : X ⟶ S`, it gives the injectivity of pullback
from the fibre `X_L` to the fibre `X_K`
(`TauCeti.AlgebraicGeometry.pullback_fiberTowerMap_injective`). For a universally closed,
quasi-separated morphism with geometrically integral fibres, it also shows that a line-bundle
class is trivial on every residue fibre exactly when it is trivial on every geometric fibre
(`TauCeti.AlgebraicGeometry.LineBundleClass.fiberwise_trivial_iff_geometrically_fiberwise_trivial`).
Pointwise, triviality on the fibre over a field-valued point depends only on the image of that
point (`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_eq_one_iff_pullback_fiberι_eq_one`),
and fibrewise triviality is compatible with every base change of the morphism
(`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_fiberι_pullback_eq_one_iff`).

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3 (flat base change).
* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.2.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Module TensorProduct

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

noncomputable section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X Y : Scheme.{u}} {fX : X ⟶ Spec (.of k)} {fY : Y ⟶ Spec (.of K)} {g : Y ⟶ X}
  (H : IsPullback g fY fX (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  [IsIntegral X] [UniversallyClosed fX] [QuasiSeparated fX]

include H in
private theorem exists_nonzero_unitHom_of_pullback_eq_one (L : InvertibleSheaf X)
    (hL : pullback g (mk L) = 1) : ∃ s : 𝟙_ X.Modules ⟶ L.obj, s ≠ 0 := by
  let : X.Over (Spec (.of k)) := ⟨fX⟩
  let : Y.Over (Spec (.of K)) := ⟨fY⟩
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace fX
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated fX
  have hg : Surjective g := MorphismProperty.of_isPullback H.flip inferInstance
  have : Nonempty Y := ⟨Classical.choose (hg.surj (Classical.arbitrary X))⟩
  obtain ⟨e⟩ := mk_eq_one_iff.mp (by rwa [pullback_mk] at hL)
  have : Nontrivial (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Y).obj 0) :=
    Module.nontrivial_of_finrank_pos (R := Γ(Y, ⊤)) (by simp)
  let eL := linearEquivTensorCohomologyZeroPullback (R := k) (R' := K)
    (X := X) (Y := Y) H L.obj
  let eT := Scheme.Modules.cohomologyBaseLinearEquivOfIso K
    (e ≪≫ (InvertibleSheaf.trivialObjIsoUnit Y).symm) 0
  have : Nontrivial (K ⊗[k] Scheme.Modules.Cohomology L.obj 0) :=
    (eL.trans eT).toEquiv.nontrivial
  have : Nontrivial (Scheme.Modules.Cohomology L.obj 0) := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.mp h
    exact not_subsingleton (K ⊗[k] Scheme.Modules.Cohomology L.obj 0) inferInstance
  obtain ⟨x, hx⟩ := exists_ne (0 : Scheme.Modules.Cohomology L.obj 0)
  refine ⟨L.obj.unitHomEquivTop.symm (Scheme.Modules.cohomologyZeroEquiv L.obj x), ?_⟩
  intro hz
  have := congrArg L.obj.unitHomEquivTop hz
  simp only [Equiv.apply_symm_apply, Scheme.Modules.unitHomEquivTop_zero] at this
  exact hx (by simpa using this)

include H in
/-- The case of `pullback_injective` where the base change is along a field extension `K / k`. -/
private theorem pullback_injective_of_algebraMap : Function.Injective (pullback g) := by
  suffices key : ∀ a : LineBundleClass X, pullback g a = 1 → a = 1 by
    intro a b hab
    exact mul_inv_eq_one.mp (key _ (by rw [pullback_mul, pullback_inv, hab, mul_inv_cancel]))
  intro a ha
  obtain ⟨L, rfl⟩ := mk_surjective a
  -- Flat base change gives nonzero global sections `s` of `L` and `t` of its dual.
  obtain ⟨s, hs⟩ := exists_nonzero_unitHom_of_pullback_eq_one H L ha
  have hdual : pullback g (mk L.dual) = 1 := by
    rw [← inv_mk, pullback_inv, ha, inv_one]
  obtain ⟨t, ht⟩ := exists_nonzero_unitHom_of_pullback_eq_one H L.dual hdual
  -- The section `s` is a nonzero functional `β` on the dual, which is mono since `X` is integral.
  let eD : L.dual.obj ≅ (ihom L.obj).obj (𝟙_ X.Modules) :=
    eqToIso (InvertibleSheaf.dual_obj L)
  let β : L.dual.obj ⟶ 𝟙_ X.Modules :=
    eD.hom ≫ (Scheme.Modules.dualHomUnitEquiv L.obj).symm s
  have hβ : β ≠ 0 := by
    rwa [Ne, Preadditive.IsIso.comp_left_eq_zero, Equiv.symm_apply_eq,
      Scheme.Modules.dualHomUnitEquiv_zero]
  have : Mono β := L.dual.mono_of_ne_zero_to_unit β hβ
  -- The composite `t ≫ β` is a nonzero global function, hence an isomorphism because
  -- `Γ(X, 𝒪_X)` is a field. So `β` is also epi, and it trivializes the dual of `L`.
  have hcomp : t ≫ β ≠ 0 := by
    intro hz
    apply ht
    exact (cancel_mono β).mp (hz.trans (zero_comp).symm)
  have : IsIso (t ≫ β) :=
    (t ≫ β).isIso_of_ne_zero_of_isField_of_isInvertible (isField_of_universallyClosed k fX) hcomp
  have : Epi β := epi_of_epi t β
  have : IsIso β := isIso_of_mono_of_epi β
  have : mk L.dual = 1 := mk_eq_one_iff.mpr ⟨asIso β⟩
  simpa only [← inv_mk, inv_eq_one] using this

omit [Algebra k K] in
/-- **Line-bundle classes are detected after any nonempty base change.** Let `X` be integral,
universally closed and quasi-separated over a field `k` (for instance proper), and let
`Y = X ×_k T` for a nonempty `k`-scheme `T`, such as `Spec K` for a field extension `K / k`.
A line bundle on `X` whose pullback to `Y` is trivial is trivial. No dimension, smoothness,
geometric integrality, rational-point or cohomological finiteness assumption is needed. -/
theorem pullback_injective {T : Scheme.{u}} {fY : Y ⟶ T} {φ : T ⟶ Spec (.of k)}
    (H : IsPullback g fY fX φ) [Nonempty T] : Function.Injective (pullback g) := by
  -- Base change further to the residue field `κ(t)` of a point of `T`, a field extension of `k`.
  obtain ⟨t⟩ : Nonempty T := inferInstance
  let ψ := T.fromSpecResidueField t
  let _ : Algebra k (T.residueField t) := (Spec.preimage (ψ ≫ φ)).hom.toAlgebra
  have hψ : Spec.map (CommRingCat.ofHom (algebraMap k (T.residueField t))) = ψ ≫ φ := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]
  have H' := (IsPullback.of_hasPullback fY ψ).paste_horiz H
  rw [← hψ] at H'
  refine Function.Injective.of_comp (f := pullback (pullback.fst fY ψ)) ?_
  intro a b hab
  simp only [Function.comp_apply, pullback_comp] at hab
  exact pullback_injective_of_algebraMap (K := T.residueField t) H' hab

end

section Fiber

variable {X S : Scheme.{u}} (c : LineBundleClass X) (f : X ⟶ S) [UniversallyClosed f]
  [QuasiSeparated f] [GeometricallyIntegral f]

/-- For a universally closed, quasi-separated morphism with geometrically integral fibres, a
line-bundle class is trivial on a fibre `Y = X ×_S Spec K` over a field-valued point `b` exactly
when it is trivial on the residue fibre over the image `t` of `b`: `Y` is the base change of that
residue fibre along the field extension `K / κ(t)` induced by `b`. -/
theorem pullback_eq_one_iff_pullback_fiberι_eq_one {K : Type u} [Field K] {Y : Scheme.{u}}
    {g : Y ⟶ X} {fY : Y ⟶ Spec (.of K)} {b : Spec (.of K) ⟶ S} (H : IsPullback g fY f b) :
    pullback g c = 1 ↔ pullback (f.fiberι (b (IsLocalRing.closedPoint K))) c = 1 := by
  let t := b (IsLocalRing.closedPoint K)
  let p := f.fiberToSpecResidueField t
  let k : Spec (.of K) ⟶ Spec (S.residueField t) :=
    Spec.map (S.descResidueField (Scheme.stalkClosedPointTo b))
  have hk : k ≫ S.fromSpecResidueField t = b :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K S b
  -- `Y` is the base change of the residue fibre along `k`, by cancelling the residue-fibre square.
  have H₂ : IsPullback (f.fiberι t) p f (S.fromSpecResidueField t) :=
    IsPullback.of_hasPullback f (S.fromSpecResidueField t)
  rw [← hk] at H
  have hw : g ≫ f = (fY ≫ k) ≫ S.fromSpecResidueField t := by rw [H.w, Category.assoc]
  rw [← H₂.lift_fst g (fY ≫ k) hw, ← pullback_comp, ← pullback_one (H₂.lift g (fY ≫ k) hw)]
  exact (pullback_injective (k := S.residueField t) (H.of_right' H₂)).eq_iff

/-- **Fibrewise triviality is stable under base change.** For a universally closed,
quasi-separated morphism `f : X ⟶ S` with geometrically integral fibres and a base change
`X' = X ×_S S'`, the pullback of a line-bundle class to `X'` is trivial on the fibre over `s'`
exactly when the class is trivial on the fibre of `f` over the image of `s'`. -/
theorem pullback_fiberι_pullback_eq_one_iff {X' S' : Scheme.{u}} {i : X' ⟶ X} {g : X' ⟶ S'}
    {h : S' ⟶ S} (H : IsPullback i g f h) (s' : S') :
    pullback (g.fiberι s') (pullback i c) = 1 ↔ pullback (f.fiberι (h s')) c = 1 := by
  -- The fibre of `g` over `s'` is the base change of the fibre of `f` over `h s'` along
  -- `Spec κ(s') ⟶ Spec κ(h s')`, through the fibre comparison map `fiberBaseChangeMap`.
  rw [pullback_comp, ← H.toCommSq.fiberBaseChangeMap_comp_fiberι s', ← pullback_comp,
    ← pullback_one (H.toCommSq.fiberBaseChangeMap s'), CommSq.fiberBaseChangeMap_def]
  exact (pullback_injective (k := S.residueField (h s')) (X := f.fiber (h s'))
    (isPullback_fiberToSpecResidueField_of_isPullback H s')).eq_iff

end Fiber

/-- For a universally closed, quasi-separated morphism with geometrically integral fibres,
triviality on the residue fibres is equivalent to triviality on all geometric fibres: pass from a
residue field to its algebraic closure with `LineBundleClass.pullback_injective`. -/
theorem fiberwise_trivial_iff_geometrically_fiberwise_trivial {X S : Scheme.{u}}
    (c : LineBundleClass X) (f : X ⟶ S) [UniversallyClosed f]
    [QuasiSeparated f] [GeometricallyIntegral f] :
    (∀ t, pullback (f.fiberι t) c = 1) ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ S),
        pullback (Limits.pullback.fst f b) c = 1 := by
  refine ⟨fun hc _ _ _ b ↦ c.pullback_eq_one_of_fiberwise_trivial f hc b, fun hc t ↦ ?_⟩
  have h := (c.pullback_eq_one_iff_pullback_fiberι_eq_one f
    (IsPullback.of_hasPullback f (S.fromSpecAlgebraicClosure t))).mp (hc _ _)
  -- Stated as a term: `rw` cannot see the closed point as a point of the scheme `Spec`.
  have hb : S.fromSpecAlgebraicClosure t (IsLocalRing.closedPoint _) = t :=
    S.fromSpecAlgebraicClosure_apply t _
  rwa [hb] at h

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

variable {S X : Scheme.{u}} (f : X ⟶ S) {k : Type u} [Field k] (g : Spec (.of k) ⟶ S)
  (L K : Type u) [Field L] [Field K] [Algebra k L] [Algebra k K] [Algebra L K]
  [IsScalarTower k L K]

/-- If the fibre `X_L` is integral, universally closed and quasi-separated over `L`, then pulling
back line-bundle classes along `X_K ⟶ X_L` is injective. -/
lemma pullback_fiberTowerMap_injective [IsIntegral (pullback (Spec.algebraMap k L ≫ g) f)]
    [UniversallyClosed (pullback.fst (Spec.algebraMap k L ≫ g) f)]
    [QuasiSeparated (pullback.fst (Spec.algebraMap k L ≫ g) f)] :
    Function.Injective (LineBundleClass.pullback (fiberTowerMap f g L K)) :=
  LineBundleClass.pullback_injective (isPullback_fiberTowerMap f g L K)

end TauCeti.AlgebraicGeometry
