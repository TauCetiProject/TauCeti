/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Quadratic
public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-!
# The Néron–Severi group of an abelian variety

For an abelian variety `A` over a field `K`, `Pic⁰(A)` is the kernel of `L ↦ φ_L`, equivalently
the kernel of the normalized Mumford correspondence
`TauCeti.GroupScheme.mumfordClass A.toOver : Pic(A) → Pic(A × A)`
(`TauCeti.GroupScheme.mem_ker_mumfordClass_iff_forall_mumfordPicardMap_app_eq_one`). Since every
line bundle on `Spec K` is trivial, it consists of the classes with `m^*c = p₁^*c · p₂^*c`
(`AbelianVariety.mem_picZero_iff`). Over an algebraically closed field this is equivalent to
Mumford's definition of `Pic⁰` by `T_x^*L ≅ L` for all closed points `x` (Mumford, §8), and these
are the classes algebraically equivalent to zero (Mumford, §8). Over a general field the condition
must be imposed on all `T`-points `x : T ⟶ A`, as in the characterization by `φ_L` above, not only
on `K`-points.

The Néron–Severi group `AbelianVariety.NeronSeveri A` is the quotient `Pic(A) / Pic⁰(A)`, that is,
`TauCeti.GroupScheme.MumfordQuotient A.toOver`. Its API (the class map, the criterion for two
classes to agree, the injective Mumford class, pullback along homomorphisms and base change) is that
of `TauCeti.GroupScheme.MumfordQuotient`.

Pullback on the Néron–Severi group is quadratic in the homomorphism for classes with trivial cube
class: `[n]^*` multiplies such a class by `n²`
(`AbelianVariety.pullback_mulBy_mk_of_cubeClass_eq_one`), so `[-1]^*` fixes it, and the
parallelogram law `(f g)^* · (f / g)^* = (f^*)² · (g^*)²` holds for the pointwise product of
homomorphisms (`AbelianVariety.pullback_mul_mk_mul_pullback_div_mk_of_cubeClass_eq_one`). These
are the cases `G = H = A` of the general laws in
`TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Quadratic`.

For a general monoid scheme the kernel of the Mumford correspondence can differ from the subgroup
of algebraically trivial classes, which is why the names `picZero` and `NeronSeveri` are reserved
for abelian varieties.

## References

* D. Mumford, *Abelian Varieties*, §8, the definition of `Pic⁰` and Theorem 1 there.
* J. S. Milne, *Abelian Varieties* (2022 revision), Corollary 12.8.
* B. Conrad, *Polarizations*, the discussion of the `Pic⁰` kernel, p. 8.
* J. S. Milne, *Abelian Varieties* (2008), §5, the corollaries of the theorem of the cube.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonObj
open AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K]

/-- The subgroup `Pic⁰(A)` of the Picard group of an abelian variety `A`: the kernel of the
normalized Mumford correspondence, equivalently of `L ↦ φ_L`. -/
noncomputable abbrev picZero (A : AbelianVariety K) : Subgroup (LineBundleClass A.toScheme) :=
  (GroupScheme.mumfordClass A.toOver).ker

/-- A class `c` on an abelian variety lies in `Pic⁰` exactly when `m^*c = p₁^*c · p₂^*c` on
`A × A`. -/
theorem mem_picZero_iff (A : AbelianVariety K) {c : LineBundleClass A.toScheme} :
    c ∈ A.picZero ↔ LineBundleClass.pullback μ[A.toOver].left c =
      LineBundleClass.pullback (fst A.toOver A.toOver).left c *
        LineBundleClass.pullback (snd A.toOver A.toOver).left c :=
  GroupScheme.mem_ker_mumfordClass_iff_of_subsingleton

/-- The **Néron–Severi group** `Pic(A) / Pic⁰(A)` of an abelian variety `A`. -/
noncomputable abbrev NeronSeveri (A : AbelianVariety K) : Type (u + 1) :=
  GroupScheme.MumfordQuotient A.toOver

/-- **`[n]^* = n²` on Néron–Severi classes.** Multiplication by `n` pulls the Néron–Severi class
of a line-bundle class `c` with trivial cube class back to its `n²`-th power. -/
theorem pullback_mulBy_mk_of_cubeClass_eq_one {A : AbelianVariety K}
    {c : LineBundleClass A.toScheme} (hc : LineBundleClass.cubeClass c = 1) (n : ℤ) :
    GroupScheme.MumfordQuotient.pullback (Hom.toOverHom (mulBy A n))
        (GroupScheme.MumfordQuotient.mk c) = GroupScheme.MumfordQuotient.mk c ^ (n ^ 2) := by
  -- In the preadditive category of commutative group objects, `[n]` is `n • 𝟙`.
  have hn : (n • (1 : CategoryTheory.End (CommGrp.mk A.toOver))).asHom =
      n • 𝟙 (CommGrp.mk A.toOver) :=
    map_zsmul (CategoryTheory.End.addEquiv (X := CommGrp.mk A.toOver)) n 1
  have h : Hom.toOverHom (mulBy A n) = (n • 𝟙 (CommGrp.mk A.toOver)).hom.hom.hom := by
    rw [toOverHom_eq_forget₂Grp_map, CommGrp.forget₂Grp_map_hom, ← intCast_asHom_eq_mulBy_hom,
      ← zsmul_one, hn]
  rw [GroupScheme.MumfordQuotient.pullback_congr h,
    GroupScheme.MumfordQuotient.pullback_zsmul_mk_of_cubeClass_eq_one hc]
  simp [GroupScheme.MumfordQuotient.pullback_id]

open scoped Hom in
/-- **The parallelogram law on Néron–Severi classes.** For a line-bundle class `c` on `A` with
trivial cube class and homomorphisms `f g : B ⟶ A`, the Néron–Severi classes of the pullbacks of
`c` along the pointwise product and quotient satisfy
`(f g)^* [c] · (f / g)^* [c] = (f^* [c])² · (g^* [c])²`. -/
theorem pullback_mul_mk_mul_pullback_div_mk_of_cubeClass_eq_one {A B : AbelianVariety K}
    {c : LineBundleClass A.toScheme} (hc : LineBundleClass.cubeClass c = 1) (f g : B ⟶ A) :
    GroupScheme.MumfordQuotient.pullback (Hom.toOverHom (f * g))
        (GroupScheme.MumfordQuotient.mk c) *
      GroupScheme.MumfordQuotient.pullback (Hom.toOverHom (f / g))
        (GroupScheme.MumfordQuotient.mk c) =
      GroupScheme.MumfordQuotient.pullback (Hom.toOverHom f)
          (GroupScheme.MumfordQuotient.mk c) ^ 2 *
        GroupScheme.MumfordQuotient.pullback (Hom.toOverHom g)
          (GroupScheme.MumfordQuotient.mk c) ^ 2 := by
  -- Transport to the homomorphisms of the underlying commutative group objects.
  have key (φ : B ⟶ A) : Hom.toOverHom φ = φ.hom.hom.hom.hom := by
    rw [toOverHom_eq_forget₂Grp_map, CommGrp.forget₂Grp_map_hom]
  have hmul : Hom.toOverHom (f * g) = (f.hom + g.hom).hom.hom.hom := by
    rw [Hom.toOverHom_mul, CommGrp.add_hom_hom_hom, key, key]
  have hdiv : Hom.toOverHom (f / g) = (f.hom - g.hom).hom.hom.hom := by
    rw [Hom.toOverHom_div, CommGrp.sub_hom_hom_hom, key, key]
  rw [GroupScheme.MumfordQuotient.pullback_congr hmul,
    GroupScheme.MumfordQuotient.pullback_congr hdiv,
    GroupScheme.MumfordQuotient.pullback_congr (key f),
    GroupScheme.MumfordQuotient.pullback_congr (key g)]
  exact GroupScheme.MumfordQuotient.pullback_add_mk_mul_pullback_sub_mk_of_cubeClass_eq_one hc _ _

end TauCeti.AlgebraicGeometry.AbelianVariety
