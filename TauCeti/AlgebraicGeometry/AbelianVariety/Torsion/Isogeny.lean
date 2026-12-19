/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic

/-!
# Torsion of isogenies

An isogeny `f : A ⟶ B` of abelian varieties whose degree is prime to `n` restricts to an
isomorphism `A[n] ≅ B[n]` of `n`-torsion group schemes. The quasi-inverse `g` with
`f ≫ g = [deg f]` and `g ≫ f = [deg f]` inverts `f` on the `n`-torsion up to multiplication by
`deg f`, which is invertible there.

## References

* J. S. Milne, *Abelian Varieties* (2008), Chapter I, Remark 8.6 and §10.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- **An isogeny of degree prime to `n` is an isomorphism on the `n`-torsion.** -/
theorem IsIsogeny.isIso_torsionMap {f : A ⟶ B} (hf : IsIsogeny f) {n : ℤ}
    (hn : IsCoprime (deg f : ℤ) n) : IsIso (GroupScheme.torsionMap f.hom n) := by
  obtain ⟨g, hfg, hgf⟩ := hf.exists_comp_eq_mulBy_deg
  refine GroupScheme.isIso_torsionMap_of_comp_eq_intCast f.hom g.hom ?_ ?_ hn
  · rw [← InducedCategory.comp_hom, hfg, intCast_asHom_eq_mulBy_hom]
  · rw [← InducedCategory.comp_hom, hgf, intCast_asHom_eq_mulBy_hom]

/-- The isomorphism `A[n] ≅ B[n]` of `n`-torsion group schemes induced by an isogeny of degree
prime to `n`. -/
noncomputable def IsIsogeny.torsionIso {f : A ⟶ B} (hf : IsIsogeny f) {n : ℤ}
    (hn : IsCoprime (deg f : ℤ) n) :
    (GroupScheme.torsion (CommGrp.mk A.toOver) n).X ≅
      (GroupScheme.torsion (CommGrp.mk B.toOver) n).X :=
  have := hf.isIso_torsionMap hn
  asIso (GroupScheme.torsionMap f.hom n)

/-- The isomorphism induced by an isogeny of degree prime to `n` is its restriction to the
`n`-torsion. -/
@[simp]
theorem IsIsogeny.torsionIso_hom {f : A ⟶ B} (hf : IsIsogeny f) {n : ℤ}
    (hn : IsCoprime (deg f : ℤ) n) : (hf.torsionIso hn).hom = GroupScheme.torsionMap f.hom n :=
  (rfl)

end TauCeti.AlgebraicGeometry.AbelianVariety
