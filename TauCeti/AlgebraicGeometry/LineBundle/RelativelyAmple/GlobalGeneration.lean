/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Relative

/-!
# Generation by high relatively ample twists

Twisting a finite-type quasi-coherent module by sufficiently high powers of a relatively ample
invertible sheaf gives finite generating sections over the preimages of any finite family of
affine opens of the base. The exponent is uniform over that family. In particular, over a
quasi-compact base one can choose a finite affine cover and a single exponent bound.

For line bundles, global generation can be tested on one affine cover of the base. Thus over a
quasi-compact base every sufficiently high relatively ample twist of any line bundle is relatively
globally generated. Taking the trivial bundle shows that relatively ample bundles are relatively
semiample. Hence a class with a positive power pulled back from a relatively ample class is
relatively semiample
(`LineBundleClass.isRelativelySemiample_of_isRelativelyAmple_of_pullback_eq_pow`).
Quasi-compactness of the base is used only to obtain a uniform exponent, rather than
separate bounds on its affine opens.

The proofs use the absolute Serre generation theorem
`InvertibleSheaf.eventually_exists_generatingSections_tensor_tensorPow_of_isAmple` and the locality
of relative global generation.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Theorem 5.17.
* The Stacks Project, Section 29.37, *Relatively ample sheaves*.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- High relatively ample twists of a finite-type quasi-coherent module have finite generating
sections over the preimages of any finite family of affine opens of the base, with one bound
on the exponent for the whole family. The family need not cover the base. -/
theorem eventually_exists_generatingSections_pullback_tensor_tensorPow_of_isRelativelyAmple
    (L : InvertibleSheaf X) (hL : (LineBundleClass.mk L).IsRelativelyAmple f)
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] {ι : Type*} [Finite ι]
    (V : ι → S.Opens) (hV : ∀ i, IsAffineOpen (V i)) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ i,
      ∃ σ : ((Scheme.Modules.pullback (f ⁻¹ᵁ V i).ι).obj
        (F ⊗ TauCeti.tensorPow L.obj n)).GeneratingSections, σ.IsFiniteType := by
  apply Filter.eventually_all.mpr
  intro i
  let j := (f ⁻¹ᵁ V i).ι
  let K := (InvertibleSheaf.pullback j).obj L
  have hK : (LineBundleClass.mk K).IsAmple := by
    rw [← LineBundleClass.pullback_mk]
    exact hL.isAmple_pullback (V i) (hV i)
  filter_upwards [K.eventually_exists_generatingSections_tensor_tensorPow_of_isAmple hK
    ((Scheme.Modules.pullback j).obj F)] with n hn
  obtain ⟨σ, hσ⟩ := hn
  let e : (Scheme.Modules.pullback j).obj (F ⊗ TauCeti.tensorPow L.obj n) ≅
      (Scheme.Modules.pullback j).obj F ⊗ TauCeti.tensorPow K.obj n :=
    (Functor.Monoidal.μIso (Scheme.Modules.pullback j) _ _).symm ≪≫
      whiskerLeftIso _ ((Scheme.Modules.pullback j).mapTensorPowIso L.obj n)
  exact ⟨_, _root_.SheafOfModules.GeneratingSections.isFiniteType_equivOfIso e.symm σ⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- Over a quasi-compact base, high twists of any line-bundle class by a relatively ample class
are relatively globally generated, with a uniform bound on the exponent over the whole base. -/
theorem IsRelativelyAmple.eventually_isRelativelyGloballyGenerated_mul_pow [CompactSpace S]
    {a : LineBundleClass X} (ha : a.IsRelativelyAmple f) (b : LineBundleClass X) :
    ∀ᶠ n : ℕ in Filter.atTop, (b * a ^ n).IsRelativelyGloballyGenerated f := by
  classical
  have : QuasiCompact f := ha.quasiCompact
  have : QuasiSeparated f := ha.quasiSeparated
  obtain ⟨s, hs, hsS⟩ :=
    isCompact_iff_finite_and_eq_biUnion_affineOpens (X := S) (U := ⊤).mp isCompact_univ
  have := hs.to_subtype
  filter_upwards
    [Filter.eventually_all.mpr fun V : s ↦
      (ha.isAmple_pullback V.val V.val.property).eventually_isGloballyGenerated_mul_pow
        (LineBundleClass.pullback _ b)] with n hn
  refine (isRelativelyGloballyGenerated_iff_of_iSup_eq_top_of_isAffineOpen
    (fun V : s ↦ (V.val : S.Opens)) (by rw [hsS, iSup_subtype'])
    (fun V ↦ V.val.property)).mpr fun V ↦ ?_
  rw [pullback_mul, pullback_pow]
  exact hn V

/-- Over a quasi-compact base, a relatively ample line-bundle class is relatively semiample. -/
theorem IsRelativelyAmple.isRelativelySemiample [CompactSpace S] {a : LineBundleClass X}
    (ha : a.IsRelativelyAmple f) : a.IsRelativelySemiample f := by
  obtain ⟨n, hn, hgen⟩ := (ha.eventually_isRelativelyGloballyGenerated_mul_pow 1).and
    (Filter.eventually_gt_atTop 0) |>.exists
  exact isRelativelySemiample_iff.mpr ⟨n, hgen, by simpa only [one_mul] using hn⟩

/-- **A class with a positive power pulled back from a relatively ample class is relatively
semiample.** Let `f : X ⟶ S` factor as `c : X ⟶ Q` followed by `q : Q ⟶ S`, with `S`
quasi-compact. If a positive power of a class `a` on `X` is the pullback along `c` of a class
relatively ample for `q`, then `a` is relatively semiample for `f`. -/
theorem isRelativelySemiample_of_isRelativelyAmple_of_pullback_eq_pow [CompactSpace S]
    {a : LineBundleClass X} {Q : Scheme.{u}} {c : X ⟶ Q} {q : Q ⟶ S} {b : LineBundleClass Q}
    {n : ℕ} (hn : 0 < n) (hf : c ≫ q = f) (hb : b.IsRelativelyAmple q)
    (h : pullback c b = a ^ n) : a.IsRelativelySemiample f := by
  refine .of_pow hn ?_
  rw [← h, ← hf]
  exact hb.isRelativelySemiample.pullback c

end TauCeti.AlgebraicGeometry.LineBundleClass
