/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.FieldTheory.IsSepClosed
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Etale
import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse
import TauCeti.AlgebraicGeometry.FiniteEtale.Fiber
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-!
# Étale isogenies and their fibers on geometric points

Let `f : A ⟶ B` be an isogeny of abelian varieties over a field `K`, of degree `d`. If `d` is
invertible in `K` then `f` is étale: it is flat, and it is unramified because composing it with
the quasi-inverse isogeny `B ⟶ A` gives multiplication by `d`, which is étale.

When `f` is étale, every point of `B` with values in a separably closed extension `Ω` of `K` is
the image of exactly `d` points of `A` with values in `Ω`: these are the lifts of the point through
the finite étale morphism `f`, which form its geometric fibre
(`TauCeti.FiniteEtaleScheme.fiberCompInclIso`), and that fibre has as many elements as the rank of
`f` (`TauCeti.FiniteEtaleScheme.natCard_fiber_obj`).
In particular `A(Ω) → B(Ω)` is surjective, so that
```text
0 → A(Ω)[f] → A(Ω) → B(Ω) → 0
```
is exact, and the kernel has `d` elements. For `Ω = Kˢ` this is the Kummer sequence of `f`.
Surjectivity on `Ω`-points holds for every étale homomorphism, which is surjective by
`AbelianVariety.surjective_of_flat`, such as multiplication by `n` when it is étale.

## Main results

* `AbelianVariety.isIsogeny_of_etale`: an étale homomorphism is an isogeny.
* `AbelianVariety.etale_of_natCast_deg_ne_zero`: a homomorphism of degree invertible in `K` is
  étale.
* `AbelianVariety.IsIsogeny.etale_of_charZero`: over a field of characteristic zero every isogeny is
  étale.
* `AbelianVariety.IsIsogeny.natCard_fiber_eq_deg`: for an étale isogeny `f` and a separably closed
  extension `Ω` of `K`, the fibers of `A(Ω) → B(Ω)` have `deg f` elements.
* `AbelianVariety.exists_comp_eq_of_isSepClosed`: for an étale homomorphism and such an `Ω`,
  `A(Ω) → B(Ω)` is surjective.
* `AbelianVariety.IsIsogeny.natCard_ker_eq_deg`: for an étale isogeny `f` and such an `Ω`, the
  kernel of `A(Ω) → B(Ω)` has `deg f` elements.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §3 and §6.
-/

public section

open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K} {f : A ⟶ B}

/-- **An étale homomorphism of abelian varieties is an isogeny**: it is proper and quasi-finite, so
finite, and it is flat, so surjective. -/
theorem isIsogeny_of_etale (f : A ⟶ B) [Etale (Hom.toSchemeHom f)] : IsIsogeny f :=
  (isIsogeny_iff f).2 ⟨.of_isProper_of_locallyQuasiFinite _, surjective_of_flat f⟩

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

variable {Ω : Type u} [Field Ω] [Algebra K Ω]

/-- An `Ω`-valued scheme point of `A` lying over an `Ω`-valued point `y` of `B` is an `Ω`-valued
point of `A` over `K`. -/
private theorem comp_hom_eq_of_comp_eq
    {y : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ B.toOver}
    {l : Spec (.of Ω) ⟶ A.toScheme} (hl : l ≫ Hom.toSchemeHom f = y.left) :
    l ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by
  rw [← Hom.toSchemeHom_comp_hom f, reassoc_of% hl]
  exact Over.w y

variable [IsSepClosed Ω]

/-- **The fibers of an étale isogeny on geometric points.** For a separably closed extension `Ω`
of `K`, every `Ω`-valued point of `B` is the image of exactly `deg f` points of `A`. -/
theorem IsIsogeny.natCard_fiber_eq_deg (hf : IsIsogeny f) [Etale (Hom.toSchemeHom f)]
    (y : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ B.toOver) :
    Nat.card {x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ A.toOver //
      x ≫ Hom.toOverHom f = y} = deg f := by
  have := hf.isFinite
  let i := ((FiniteEtaleScheme.fiberCompInclIso y.left).app
    (FiniteEtaleScheme.ofHom (Hom.toSchemeHom f))).toEquiv
  rw [deg_eq_finrank hf (y.left (default : Spec (.of Ω)))]
  refine (Nat.card_congr (Equiv.trans ?_ i.symm)).trans
    (FiniteEtaleScheme.natCard_fiber_obj (.ofHom (Hom.toSchemeHom f)) y.left)
  exact
    { toFun x := Over.homMk x.val.left (congrArg Over.Hom.left x.property)
      invFun l := ⟨Over.homMk l.left (comp_hom_eq_of_comp_eq (Over.w l)),
        Over.OverMorphism.ext (Over.w l)⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- **An étale homomorphism is surjective on geometric points.** For a separably closed
extension `Ω` of `K`, every `Ω`-valued point of `B` is the image of an `Ω`-valued point of `A`.
Such a homomorphism is flat, hence surjective (`AbelianVariety.surjective_of_flat`). -/
theorem exists_comp_eq_of_isSepClosed [Etale (Hom.toSchemeHom f)]
    (y : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ B.toOver) :
    ∃ x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ A.toOver,
      x ≫ Hom.toOverHom f = y := by
  have := surjective_of_flat f
  obtain ⟨a, ha⟩ := (Hom.toSchemeHom f).surjective (y.left (default : Spec (.of Ω)))
  -- The fiber of `f` over `y` is étale over `Ω`, so it has an `Ω`-valued point.
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (Hom.toSchemeHom f) y.left a ha
  exact ⟨Over.homMk l (comp_hom_eq_of_comp_eq hl), Over.OverMorphism.ext hl⟩

variable (Ω) in
/-- **The kernel of an étale isogeny on geometric points has as many elements as the degree.** -/
theorem IsIsogeny.natCard_ker_eq_deg (hf : IsIsogeny f) [Etale (Hom.toSchemeHom f)] :
    Nat.card (IsMonHom.monoidHom (Hom.toOverHom f)
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))))).ker = deg f :=
  (Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by
    rw [MonoidHom.mem_ker, IsMonHom.monoidHom_apply])).trans (hf.natCard_fiber_eq_deg 1)

end TauCeti.AlgebraicGeometry.AbelianVariety
