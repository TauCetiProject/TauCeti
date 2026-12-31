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
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RationalPoint
import TauCeti.CategoryTheory.Comma.Over.Lift

/-!
# Étale isogenies and surjectivity on geometric points

Let `f : A ⟶ B` be an isogeny of abelian varieties over a field `K`, of degree `d`. If `d` is
invertible in `K` then `f` is étale: it is flat, and it is unramified because composing it with
the quasi-inverse isogeny `B ⟶ A` gives multiplication by `d`, which is étale. Conversely, an étale
homomorphism is automatically an isogeny (`AbelianVariety.isIsogeny_of_etale`).

When `f` is étale, or only smooth, every point of `B` with values in a separably closed extension
`Ω` of `K` is the image of a point of `A` with values in `Ω`, so that
```text
0 → A(Ω)[f] → A(Ω) → B(Ω) → 0
```
is exact. For `Ω = Kˢ` this is the Kummer sequence of `f`. If `f` is an isogeny, the kernel has
`deg f` elements (`AbelianVariety.natCard_ker_mapHom_eq_deg`, in
`TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.SeparableDegree`).

## Main results

* `AbelianVariety.etale_of_natCast_deg_ne_zero`: a homomorphism of degree invertible in `K` is
  étale.
* `AbelianVariety.IsIsogeny.etale_of_charZero`: over a field of characteristic zero every isogeny is
  étale.
* `AbelianVariety.exists_comp_eq_of_isSepClosed`: for a smooth homomorphism, for instance an étale
  one, and a separably closed extension `Ω` of `K`, `A(Ω) → B(Ω)` is surjective.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §3 and §6.
-/

public section

open CategoryTheory AlgebraicGeometry Limits

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K} {f : A ⟶ B}

/-- **A homomorphism of degree invertible in the ground field is étale.** Such a homomorphism has
nonzero degree, so it is an isogeny. -/
theorem etale_of_natCast_deg_ne_zero (hd : (deg f : K) ≠ 0) : Etale (Hom.toSchemeHom f) := by
  have hf : IsIsogeny f := not_not.mp fun h ↦ hd (by rw [(deg_eq_zero_iff f).mpr h, Nat.cast_zero])
  obtain ⟨g, hfg, -⟩ := hf.exists_comp_eq_mulBy_deg
  have : Etale (Hom.toSchemeHom f ≫ Hom.toSchemeHom g) := by
    rw [← Hom.toSchemeHom_comp, hfg]
    exact A.etale_mulBy_of_intCast_ne_zero (by exact_mod_cast hd)
  have : FormallyUnramified (Hom.toSchemeHom f) := .of_comp _ (Hom.toSchemeHom g)
  have := hf.isFinite
  have := hf.flat
  exact .of_formallyUnramified_of_flat _

/-- **Over a field of characteristic zero every isogeny is étale**, since its degree is
invertible. -/
theorem IsIsogeny.etale_of_charZero [CharZero K] (hf : IsIsogeny f) :
    Etale (Hom.toSchemeHom f) :=
  etale_of_natCast_deg_ne_zero (Nat.cast_ne_zero.2 (deg_pos hf).ne')

/-- **A smooth homomorphism is surjective on geometric points.** For a separably closed
extension `Ω` of `K`, every `Ω`-valued point of `B` is the image of an `Ω`-valued point of `A`. This
applies in particular to étale homomorphisms. A smooth homomorphism is flat, hence surjective
(`AbelianVariety.surjective_of_flat`). -/
theorem exists_comp_eq_of_isSepClosed [Smooth (Hom.toSchemeHom f)] {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] [Algebra K Ω]
    (y : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ B.toOver) :
    ∃ x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ A.toOver,
      x ≫ Hom.toOverHom f = y := by
  have := surjective_of_flat f
  obtain ⟨l, hl⟩ := ((Hom.toSchemeHom f).exists_comp_eq_iff_mem_range_of_smooth y.left).mpr
    ((Hom.toSchemeHom f).surjective _)
  exact ⟨_, (((Hom.toOverHom f).liftEquiv y).symm ⟨l, hl⟩).property⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
