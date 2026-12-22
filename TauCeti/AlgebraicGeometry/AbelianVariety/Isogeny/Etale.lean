/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.FieldTheory.IsSepClosed
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Etale
import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

/-!
# Étale isogenies and their fibres on geometric points

Let `f : A ⟶ B` be an isogeny of abelian varieties over a field `K`, of degree `d`. If `d` is
invertible in `K` then `f` is étale: it is flat, and it is unramified because composing it with
the quasi-inverse isogeny `B ⟶ A` gives multiplication by `d`, which is étale.

When `f` is étale, every point of `B` with values in a separably closed extension `Ω` of `K` is
the image of exactly `d` points of `A` with values in `Ω`. In particular `A(Ω) → B(Ω)` is
surjective, so that
```text
0 → A(Ω)[f] → A(Ω) → B(Ω) → 0
```
is exact, and the kernel has `d` elements. For `Ω = Kˢ` this is the Kummer sequence of `f`.

## Main results

* `AbelianVariety.IsIsogeny.etale_of_deg_ne_zero`: an isogeny of degree invertible in `K` is étale.
* `AbelianVariety.IsIsogeny.natCard_fibre_eq_deg`: the fibres of `A(Ω) → B(Ω)` have `deg f`
  elements.
* `AbelianVariety.IsIsogeny.exists_comp_eq_of_isSepClosed`: `A(Ω) → B(Ω)` is surjective.
* `AbelianVariety.IsIsogeny.natCard_ker_eq_deg`: the kernel of `A(Ω) → B(Ω)` has `deg f` elements.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §3 and §6.
-/

public section

open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K} {f : A ⟶ B}

/-- **An isogeny of degree invertible in the ground field is étale.** -/
theorem IsIsogeny.etale_of_deg_ne_zero (hf : IsIsogeny f) (hd : (deg f : K) ≠ 0) :
    Etale (Hom.toSchemeHom f) := by
  obtain ⟨g, hfg, -⟩ := hf.exists_comp_eq_mulBy_deg
  have : Etale (Hom.toSchemeHom f ≫ Hom.toSchemeHom g) := by
    rw [← Hom.toSchemeHom_comp, hfg]
    exact A.etale_mulBy_of_intCast_ne_zero (by exact_mod_cast hd)
  have : FormallyUnramified (Hom.toSchemeHom f) := .of_comp _ (Hom.toSchemeHom g)
  have := hf.isFinite
  have := hf.flat
  exact .of_formallyUnramified_of_flat _

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra K Ω]

/-- **The fibres of an étale isogeny on geometric points.** For a separably closed extension `Ω`
of `K`, every `Ω`-valued point of `B` is the image of exactly `deg f` points of `A`. -/
theorem IsIsogeny.natCard_fibre_eq_deg (hf : IsIsogeny f) [Etale (Hom.toSchemeHom f)]
    (y : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ B.toOver) :
    Nat.card {x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ A.toOver //
      x ≫ Hom.toOverHom f = y} = deg f := by
  have := hf.isFinite
  -- The points over `y` are the sections of the pullback of `f` along `y`.
  let q : pullback (Hom.toSchemeHom f) y.left ⟶ Spec (.of Ω) := pullback.snd _ _
  let s : Spec (.of Ω) := default
  have hq : q.finrank s = deg f :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _
      (IsPullback.of_hasPullback (Hom.toSchemeHom f) y.left) s).trans (deg_eq_finrank hf _).symm
  rw [← hq, ← q.natCard_eq_finrank_of_etale s]
  refine Nat.card_congr
    { toFun x := Over.homMk (pullback.lift x.val.left (𝟙 _)
        ((congrArg Over.Hom.left x.property).trans (Category.id_comp _).symm))
        (pullback.lift_snd _ _ _)
      invFun t := ⟨Over.homMk (t.left ≫ pullback.fst _ _) (by
          have ht : t.left ≫ q = 𝟙 _ := Over.w t
          rw [Category.assoc, ← Hom.toSchemeHom_comp_hom f, pullback.condition_assoc,
            reassoc_of% ht, Over.w y]), by
          have ht : t.left ≫ q = 𝟙 _ := Over.w t
          ext1
          exact (Category.assoc _ _ _).trans ((congrArg (t.left ≫ ·) pullback.condition).trans
            ((reassoc_of% ht) _))⟩
      left_inv x := Subtype.ext (Over.OverMorphism.ext (pullback.lift_fst _ _ _))
      right_inv t := Over.OverMorphism.ext (pullback.hom_ext (pullback.lift_fst _ _ _)
        ((pullback.lift_snd _ _ _).trans (Over.w t).symm)) }

/-- **An étale isogeny is surjective on geometric points.** -/
theorem IsIsogeny.exists_comp_eq_of_isSepClosed (hf : IsIsogeny f) [Etale (Hom.toSchemeHom f)]
    (y : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ B.toOver) :
    ∃ x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ A.toOver,
      x ≫ Hom.toOverHom f = y := by
  have h : 0 < Nat.card {x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ A.toOver //
      x ≫ Hom.toOverHom f = y} := (hf.natCard_fibre_eq_deg y).symm ▸ deg_pos hf
  exact nonempty_subtype.mp (Nat.card_pos_iff.mp h).1

variable (Ω) in
/-- **The kernel of an étale isogeny on geometric points has as many elements as the degree.** -/
theorem IsIsogeny.natCard_ker_eq_deg (hf : IsIsogeny f) [Etale (Hom.toSchemeHom f)] :
    Nat.card (IsMonHom.monoidHom (Hom.toOverHom f)
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))))).ker = deg f :=
  hf.natCard_fibre_eq_deg 1

end TauCeti.AlgebraicGeometry.AbelianVariety
