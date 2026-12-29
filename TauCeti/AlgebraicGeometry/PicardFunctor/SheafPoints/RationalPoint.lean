/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints.InfiniteGalois
import TauCeti.AlgebraicGeometry.PicardFunctor.GenusZero.Basic

/-!
# Galois descent for line bundles on a scheme with a rational point

Let `p : Y ⟶ Spec k` be geometrically integral, universally closed and quasi-separated, for instance
a proper geometrically integral curve, and let `K / k` be a Galois extension, possibly infinite,
such as a separable closure of `k`. Pullback along `Y_K ⟶ Y` sends `Pic(Y)` into the group
`Pic(Y_K)^{Gal(K/k)}` of Galois-invariant line-bundle classes, and it is injective
(`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_injective`).

**If `Y` has a `k`-rational point, then `Pic(Y) ≅ Pic(Y_K)^{Gal(K/k)}`**
(`TauCeti.AlgebraicGeometry.lineBundleClassMulEquivGaloisInvariantsOfSection`), so a line-bundle
class on `Y_K` is Galois-invariant exactly when it is the pullback of a class on `Y`
(`TauCeti.AlgebraicGeometry.mem_lineBundleClassGaloisInvariants_iff_of_section`). Indeed both sides
are the `k`-points `Pic_{Y/k}(k)` of the relative Picard sheaf. For any other model of `Y_K`, with
its morphisms over `Y` lying over the automorphisms of `K`, the same criterion is
`TauCeti.AlgebraicGeometry.LineBundleClass.mem_range_pullback_iff_of_isPullback_of_section`.

The rational point cannot be dropped. Let `Y` be a smooth proper geometrically connected curve of
genus zero over `k` and `K` a separable closure. Then every Galois-invariant class on `Y_K` comes
from `Y` only if `Y` has a `k`-rational point
(`TauCeti.AlgebraicGeometry.forall_mem_lineBundleClassGaloisInvariants_iff_of_genus_eq_zero`). For
the pointless real conic, the class of degree one on `Y_ℂ ≅ ℙ¹` is invariant and does not descend.

## References

* B. Poonen, *Rational points on varieties*, Corollary 6.7.8 and Exercise 6.10.
* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.2.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) (K : Type u) [Field K]
  [Algebra k K]

section RationalPoint

variable [GeometricallyIntegral p] [UniversallyClosed p] [QuasiSeparated p] [IsGalois k K]
  (s : Spec (.of k) ⟶ Y) (hs : s ≫ p = 𝟙 _)

/-- **Galois descent for line bundles on a scheme with a rational point.** Let `p : Y ⟶ Spec k` be
geometrically integral, universally closed and quasi-separated with a `k`-rational point `s`, and
let `K / k` be a Galois extension, possibly infinite. Pullback along `Y_K ⟶ Y` is an isomorphism
from `Pic(Y)` to the group `Pic(Y_K)^{Gal(K/k)}` of Galois-invariant line-bundle classes
(`coe_lineBundleClassMulEquivGaloisInvariantsOfSection_apply`). -/
def lineBundleClassMulEquivGaloisInvariantsOfSection :
    LineBundleClass Y ≃* lineBundleClassGaloisInvariants p K (K ≃ₐ[k] K) (𝟙 _) :=
  haveI : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton p
  (AddEquiv.toMultiplicativeRight (AddEquiv.ofBijective (picardSheafPoints.ofLineBundleClass p)
    (picardSheafPoints.ofLineBundleClass_bijective_of_section p s hs))).trans
    (picardSheafPointsMulEquivGaloisInvariantsOfIsGalois p
      ⟨⊥, inferInstance, pullback.lift (𝟙 _) (Spec.algebraMap k (⊥ : IntermediateField k K) ≫ s)
        (by simp [hs]), pullback.lift_fst _ _ _⟩)

/-- The isomorphism `Pic(Y) ≅ Pic(Y_K)^{Gal(K/k)}` is pullback along `Y_K ⟶ Y`. -/
@[simp]
theorem coe_lineBundleClassMulEquivGaloisInvariantsOfSection_apply (a : LineBundleClass Y) :
    (lineBundleClassMulEquivGaloisInvariantsOfSection p K s hs a :
        LineBundleClass (pullback (Spec.algebraMap k K ≫ 𝟙 _) p)) =
      LineBundleClass.pullback (pullback.snd (Spec.algebraMap k K ≫ 𝟙 _) p) a := by
  rw [lineBundleClassMulEquivGaloisInvariantsOfSection, MulEquiv.trans_apply,
    AddEquiv.toMultiplicativeRight_apply_apply, AddEquiv.ofBijective_apply]
  exact coe_picardSheafPointsMulEquivGaloisInvariantsOfIsGalois_ofLineBundleClass p _ a

/-- The class on `Y` corresponding to a Galois-invariant class `c` on `Y_K` pulls back to `c`. -/
@[simp]
theorem pullback_lineBundleClassMulEquivGaloisInvariantsOfSection_symm_apply
    (c : lineBundleClassGaloisInvariants p K (K ≃ₐ[k] K) (𝟙 _)) :
    LineBundleClass.pullback (pullback.snd (Spec.algebraMap k K ≫ 𝟙 _) p)
        ((lineBundleClassMulEquivGaloisInvariantsOfSection p K s hs).symm c) = c := by
  rw [← coe_lineBundleClassMulEquivGaloisInvariantsOfSection_apply p K s hs,
    MulEquiv.apply_symm_apply]

include hs in
/-- On a scheme with a `k`-rational point, a line-bundle class on `Y_K` is Galois-invariant exactly
when it is the pullback of a class on `Y`. -/
theorem mem_lineBundleClassGaloisInvariants_iff_of_section
    {c : LineBundleClass (pullback (Spec.algebraMap k K ≫ 𝟙 _) p)} :
    c ∈ lineBundleClassGaloisInvariants p K (K ≃ₐ[k] K) (𝟙 _) ↔
      c ∈ Set.range (LineBundleClass.pullback (pullback.snd (Spec.algebraMap k K ≫ 𝟙 _) p)) :=
  ⟨fun h ↦
    ⟨_, pullback_lineBundleClassMulEquivGaloisInvariantsOfSection_symm_apply p K s hs ⟨c, h⟩⟩,
    fun ⟨a, ha⟩ ↦ ha ▸ coe_lineBundleClassMulEquivGaloisInvariantsOfSection_apply p K s hs a ▸
      Subtype.property _⟩

include hs in
/-- **Galois descent on any model of the base change.** Let `Y'` be a base change of `Y` along
`Spec K ⟶ Spec k`, with projections `g : Y' ⟶ Y` and `q : Y' ⟶ Spec K`, and for each
`σ ∈ Gal(K/k)` let `φ σ : Y' ⟶ Y'` be the morphism over `Y` lying over `Spec σ`. If `Y` has a
`k`-rational point, then a line-bundle class on `Y'` is the pullback of a class on `Y` exactly when
every `φ σ` fixes it. -/
theorem LineBundleClass.mem_range_pullback_iff_of_isPullback_of_section {Y' : Scheme.{u}}
    {g : Y' ⟶ Y} {q : Y' ⟶ Spec (.of K)} (H : IsPullback g q p (Spec.algebraMap k K))
    {φ : (K ≃ₐ[k] K) → (Y' ⟶ Y')} (hφ : ∀ σ, φ σ ≫ g = g)
    (hφ' : ∀ σ : K ≃ₐ[k] K, φ σ ≫ q = q ≫ Spec.map (CommRingCat.ofHom (σ : K →+* K)))
    {c : LineBundleClass Y'} :
    c ∈ Set.range (LineBundleClass.pullback g) ↔ ∀ σ, LineBundleClass.pullback (φ σ) c = c := by
  have H' : IsPullback q g (Spec.algebraMap k K ≫ 𝟙 _) p := by
    simpa only [Category.comp_id] using H.flip
  let e := H'.isoPullback
  have he₁ : e.hom ≫ Limits.pullback.fst _ _ = q := H'.isoPullback_hom_fst
  have he₂ : e.hom ≫ Limits.pullback.snd _ _ = g := H'.isoPullback_hom_snd
  -- Under `e`, the morphism `φ σ` is the action of `σ` on `Spec K ×_k Y`.
  have hact (σ : K ≃ₐ[k] K) :
      φ σ ≫ e.hom = e.hom ≫ ((Over.pullback p).map (Scheme.specComapOverHom (𝟙 _) σ)).left := by
    refine Limits.pullback.hom_ext ?_ ?_
    · simp [he₁, reassoc_of% he₁, hφ', TauCeti.AffineInvariantQuotient.specComap_algEquiv]
    · simp [he₂, hφ]
  obtain ⟨b, rfl⟩ := (LineBundleClass.pullbackEquiv e).surjective c
  have hinj : Function.Injective (LineBundleClass.pullback e.hom) := fun a b h ↦
    (LineBundleClass.pullbackEquiv e).injective (by simpa using h)
  have hg (a : LineBundleClass Y) : LineBundleClass.pullback g a =
      LineBundleClass.pullback e.hom (LineBundleClass.pullback (Limits.pullback.snd _ p) a) := by
    rw [LineBundleClass.pullback_comp, he₂]
  simp only [LineBundleClass.pullbackEquiv_apply, Set.mem_range, hg, hinj.eq_iff]
  rw [← Set.mem_range, ← mem_lineBundleClassGaloisInvariants_iff_of_section p K s hs,
    mem_lineBundleClassGaloisInvariants]
  refine forall_congr' fun σ ↦ ?_
  rw [LineBundleClass.pullback_comp, hact, ← LineBundleClass.pullback_comp, hinj.eq_iff]

end RationalPoint

section GenusZero

variable [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k))] [GeometricallyConnected (Y ↘ Spec (.of k))]
  [IsSepClosure k K]

/-- **On a curve of genus zero, all Galois-invariant classes descend exactly when there is a
rational point.** Let `Y` be a smooth proper geometrically connected curve of genus zero over `k`
and `K` a separable closure of `k`. Every Galois-invariant line-bundle class on `Y_K` is the
pullback of a class on `Y` if and only if `Y` has a `k`-rational point. So the rational point in
`lineBundleClassMulEquivGaloisInvariantsOfSection` cannot be dropped. -/
theorem forall_mem_lineBundleClassGaloisInvariants_iff_of_genus_eq_zero
    (hg : Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Y).obj 1) = 0) :
    (∀ c ∈ lineBundleClassGaloisInvariants (Y ↘ Spec (.of k)) K (K ≃ₐ[k] K) (𝟙 _),
      c ∈ Set.range (LineBundleClass.pullback
        (pullback.snd (Spec.algebraMap k K ≫ 𝟙 _) (Y ↘ Spec (.of k))))) ↔
      ∃ s : Spec (.of k) ⟶ Y, s ≫ (Y ↘ Spec (.of k)) = 𝟙 _ := by
  refine ⟨fun h ↦ ?_, fun ⟨s, hs⟩ c hc ↦
    (mem_lineBundleClassGaloisInvariants_iff_of_section _ K s hs).1 hc⟩
  rw [← picardSheafPoints.ofLineBundleClass_surjective_iff_of_genus_eq_zero hg]
  intro x
  let e := picardSheafPointsMulEquivGaloisInvariantsOfIsSepClosure (Y ↘ Spec (.of k)) K
  obtain ⟨a, ha⟩ := h _ (e (.ofAdd x)).property
  refine ⟨.ofMul a, Multiplicative.ofAdd.injective (e.injective (Subtype.ext ?_))⟩
  rw [← ha]
  exact coe_picardSheafPointsMulEquivGaloisInvariantsOfIsGalois_ofLineBundleClass _ _ a

end GenusZero

end

end TauCeti.AlgebraicGeometry
