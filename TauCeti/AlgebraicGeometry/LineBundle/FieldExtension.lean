/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Trivial
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.Hom.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Dual
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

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
the line bundle and its dual, which trivialize it because `Γ(X, 𝒪_X)` is a field
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_eq_one_iff_exists_ne_zero_of_isField`).
No dimension bound or cohomological finiteness assumption is needed.

The scheme need not be smooth, geometrically integral or have a rational point, and `X_K` need
not be reduced or irreducible. Without universal closedness the statement fails: the Picard group
of the affine real conic `x² + y² = 1` has order two, while its base change to `ℂ` is `𝔾_m`,
whose Picard group is trivial.

This gives the injectivity of `Pic(X)` into the `k`-points of the relative Picard sheaf,
in particular for curves without rational points. For a universally closed, quasi-separated
morphism with geometrically integral fibres, it also shows that a line-bundle class is trivial on
every residue fibre exactly when it is trivial on every geometric fibre
(`TauCeti.AlgebraicGeometry.LineBundleClass.fiberwise_trivial_iff_geometrically_fiberwise_trivial`).
Pointwise, triviality on the fibre over a field-valued point depends only on the image of that
point (`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_eq_one_iff_pullback_fiberι_eq_one`),
so fibrewise triviality is compatible with every base change of the morphism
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
private theorem exists_ne_zero_section_of_pullback_eq_one (L : InvertibleSheaf X)
    (hL : pullback g (mk L) = 1) : ∃ s : Γ(L.obj, ⊤), s ≠ 0 := by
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
  have : Nontrivial Γ(L.obj, ⊤) := (Scheme.Modules.cohomologyZeroEquiv L.obj).symm.nontrivial
  exact exists_ne 0

include H in
/-- The case of `pullback_injective` where the base change is along a field extension `K / k`. -/
private theorem pullback_injective_of_algebraMap : Function.Injective (pullback g) := by
  suffices key : ∀ a : LineBundleClass X, pullback g a = 1 → a = 1 by
    intro a b hab
    exact mul_inv_eq_one.mp (key _ (by rw [pullback_mul, pullback_inv, hab, mul_inv_cancel]))
  intro a ha
  obtain ⟨L, rfl⟩ := mk_surjective a
  -- Flat base change gives nonzero global sections of `L` and of its dual.
  obtain ⟨s, hs⟩ := exists_ne_zero_section_of_pullback_eq_one H L ha
  have hdual : pullback g (mk L.dual) = 1 := by
    rw [← inv_mk, pullback_inv, ha, inv_one]
  obtain ⟨t, ht⟩ := exists_ne_zero_section_of_pullback_eq_one H L.dual hdual
  have hinv : mk L * mk L.dual = 1 := by rw [← inv_mk, mul_inv_cancel]
  exact (InvertibleSheaf.mk_eq_one_iff_exists_ne_zero_of_isField
    (isField_of_universallyClosed k fX) hinv).mpr ⟨⟨s, hs⟩, ⟨t, ht⟩⟩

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
  have : UniversallyClosed p := universallyClosed_snd f (S.fromSpecResidueField t)
  have : QuasiSeparated p :=
    inferInstanceAs (QuasiSeparated (Limits.pullback.snd f (S.fromSpecResidueField t)))
  -- `Y` is the base change of the residue fibre along `k`, via the pasted pullback square.
  have H₁ := IsPullback.of_hasPullback p k
  have H₂ : IsPullback (f.fiberι t) p f (S.fromSpecResidueField t) :=
    IsPullback.of_hasPullback f (S.fromSpecResidueField t)
  have H' := H₁.paste_horiz H₂
  rw [hk] at H'
  let e := H.isoPullback ≪≫ H'.isoPullback.symm
  have he : e.hom ≫ Limits.pullback.fst p k ≫ f.fiberι t = g := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, IsPullback.isoPullback_inv_fst,
      IsPullback.isoPullback_hom_fst]
  rw [← he, ← pullback_comp, ← pullbackEquiv_apply, (pullbackEquiv e).map_eq_one_iff,
    ← pullback_comp, ← pullback_one (Limits.pullback.fst p k)]
  exact (pullback_injective (k := S.residueField t) H₁).eq_iff

/-- **Fibrewise triviality is stable under base change.** For a universally closed,
quasi-separated morphism `f : X ⟶ S` with geometrically integral fibres and a base change
`X' = X ×_S S'`, the pullback of a line-bundle class to `X'` is trivial on the fibre over `s'`
exactly when the class is trivial on the fibre of `f` over the image of `s'`. -/
theorem pullback_fiberι_pullback_eq_one_iff {X' S' : Scheme.{u}} {i : X' ⟶ X} {g : X' ⟶ S'}
    {h : S' ⟶ S} (H : IsPullback i g f h) (s' : S') :
    pullback (g.fiberι s') (pullback i c) = 1 ↔ pullback (f.fiberι (h s')) c = 1 := by
  have H' : IsPullback (g.fiberι s' ≫ i) (g.fiberToSpecResidueField s') f
      (S'.fromSpecResidueField s' ≫ h) :=
    (IsPullback.of_hasPullback g (S'.fromSpecResidueField s')).paste_horiz H
  have hs' := congrArg h (Scheme.fromSpecResidueField_apply s' (IsLocalRing.closedPoint _))
  rw [pullback_comp]
  -- The image of the closed point under a composite is computed by applying the maps in turn.
  exact (c.pullback_eq_one_iff_pullback_fiberι_eq_one f H').trans (by rw [← hs']; rfl)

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
  let k := S.residueField t
  let b : Spec (.of (AlgebraicClosure k)) ⟶ S :=
    Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) ≫ S.fromSpecResidueField t
  -- Points of a composite are computed by applying the two maps in turn.
  have hb : b (IsLocalRing.closedPoint _) = t := Scheme.fromSpecResidueField_apply t _
  have h := (c.pullback_eq_one_iff_pullback_fiberι_eq_one f
    (IsPullback.of_hasPullback f b)).mp (hc _ b)
  rwa [hb] at h

end TauCeti.AlgebraicGeometry.LineBundleClass
