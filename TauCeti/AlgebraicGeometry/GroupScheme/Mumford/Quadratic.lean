/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Kernel
public import TauCeti.AlgebraicGeometry.LineBundle.Cube.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
import Mathlib.Tactic.Abel

/-!
# Pullback of Mumford classes along sums of homomorphisms

Let `G` and `H` be commutative group objects of `Over S`, for instance abelian varieties over a
field, and let `c` be a line-bundle class on `G` whose cube class is trivial. Homomorphisms
`H ⟶ G` form an additive group (`CategoryTheory.CommGrp.instPreadditive`), whose sum is the
pointwise product.
The class of `c` in the quotient `MumfordQuotient G` of the Picard group by the kernel of the
Mumford correspondence (the Néron–Severi group, for an abelian variety) pulls back along
homomorphisms, and this pullback is quadratic in the homomorphism:

* `n • f` pulls the class back to the `n²`-th power of its pullback along `f`; in particular
  `[n]^*` acts on the class by `n²` and `[-1]^*` fixes it;
* the parallelogram law `(f + g)^* · (f - g)^* = (f^*)² · (g^*)²` holds.

Both follow from the injectivity of the Mumford correspondence on `MumfordQuotient H`: the Mumford
class of `f^*c` on `H ×ₛ H` is the pairing `⟨p₁ ≫ f, p₂ ≫ f⟩_c` of the two projections composed
with `f`, and a trivial cube class makes the pairing bimultiplicative. Unlike the formulas for the
pullback of `c` itself along `[n]` (`LineBundleClass.pullback_zpow_of_cubeClass_eq_one`), no
symmetry or normalization of `c` is needed: classes in `MumfordQuotient` only see the pairing.

The results are conditional on `cubeClass c = 1`. On an abelian scheme over a locally Noetherian
base this hypothesis is the theorem of the cube (`LineBundleClass.cubeClass_eq_one`). On an abelian
variety these laws give `[n]^* = n²` and the parallelogram law on the Néron–Severi group for every
class.

## Main results

* `TauCeti.GroupScheme.MumfordQuotient.pullback_zsmul_mk_of_cubeClass_eq_one`:
  `(n • f)^* [c] = (f^* [c]) ^ n²`.
* `TauCeti.GroupScheme.MumfordQuotient.pullback_add_mk_mul_pullback_sub_mk_of_cubeClass_eq_one`:
  `(f + g)^* [c] · (f - g)^* [c] = (f^* [c])² · (g^* [c])²`.

## References

* D. Mumford, *Abelian Varieties*, §6, the corollaries of the theorem of the cube.
* J. S. Milne, *Abelian Varieties* (2008), §5: for any line bundle `L`, the cube theorem gives
  `(f + g)^*L ⊗ (f - g)^*L ≅ (f^*L)² ⊗ g^*(L ⊗ [-1]^*L)` and the formula for `[n]^*L`; in the
  quotient by the kernel of the Mumford correspondence, `[-1]^*L` and `L` have the same class
  when the cube class of `L` is trivial.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace TauCeti.GroupScheme.MumfordQuotient

open TauCeti.AlgebraicGeometry LineBundleClass

universe u

variable {S : Scheme.{u}} {G H : CommGrp (Over S)} {c : LineBundleClass G.X.left}

/-- **`[n]^*` acts by `n²` on Mumford classes.** For a class `c` with trivial cube class and a
homomorphism `f` of commutative group objects, pulling the class of `c` back along `n • f` gives the
`n²`-th power of its pullback along `f`. -/
theorem pullback_zsmul_mk_of_cubeClass_eq_one (hc : cubeClass c = 1) (f : H ⟶ G) (n : ℤ) :
    pullback (n • f).hom.hom.hom (mk c) = pullback f.hom.hom.hom (mk c) ^ (n ^ 2) := by
  apply toMumfordClass_injective
  -- Pull the class back through the pairing before unfolding `n • f` to a pointwise power.
  simp only [map_zpow, pullback_mk, toMumfordClass_mk, mumfordClass_eq_pairing, pairing_pullback]
  simp only [CommGrp.zsmul_hom_hom_hom, GrpObj.comp_zpow, pairing_zpow_zpow_of_cubeClass_eq_one hc,
    sq]

/-- **The parallelogram law for Mumford classes.** For a class `c` with trivial cube class and two
homomorphisms `f` and `g` of commutative group objects, the classes of the pullbacks of `c` satisfy
`(f + g)^* [c] · (f - g)^* [c] = (f^* [c])² · (g^* [c])²`. -/
theorem pullback_add_mk_mul_pullback_sub_mk_of_cubeClass_eq_one (hc : cubeClass c = 1)
    (f g : H ⟶ G) :
    pullback (f + g).hom.hom.hom (mk c) * pullback (f - g).hom.hom.hom (mk c) =
      pullback f.hom.hom.hom (mk c) ^ 2 * pullback g.hom.hom.hom (mk c) ^ 2 := by
  apply toMumfordClass_injective
  -- Pull the classes back through the pairing before unfolding `f ± g` to pointwise operations.
  simp only [map_mul, map_pow, pullback_mk, toMumfordClass_mk, mumfordClass_eq_pairing,
    pairing_pullback]
  simp only [CommGrp.add_hom_hom_hom, CommGrp.sub_hom_hom_hom, MonObj.comp_mul, GrpObj.comp_div,
    ← pairingHom_apply hc, map_mul, map_div, mul_apply, div_apply]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_pow]
  abel

end TauCeti.GroupScheme.MumfordQuotient
