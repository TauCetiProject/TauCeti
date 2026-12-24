/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Kernel
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Ample
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Translation.Basic

/-!
# The Néron–Severi group of an abelian variety

For an abelian variety `A` over a field `K`, `Pic⁰(A)` is the kernel of `L ↦ φ_L`, equivalently
the kernel of the normalized Mumford correspondence
`TauCeti.GroupScheme.mumfordClass A.toOver : Pic(A) → Pic(A × A)`
(`TauCeti.GroupScheme.mem_ker_mumfordClass_iff_forall_mumfordPicardMap_app_eq_one`). Since every
line bundle on `Spec K` is trivial, it consists of the classes with `m^*c = p₁^*c · p₂^*c`
(`AbelianVariety.mem_picZero_iff`). Over an algebraically closed field this is equivalent to
Mumford's definition of `Pic⁰` by `T_x^*L ≅ L` for all closed points `x`, which are the
`K`-points (Mumford, §8): this is the seesaw argument of
`AbelianVariety.mem_picZero_iff_forall_pullback_mulLeft`. These are the classes algebraically
equivalent to zero (Mumford, §8). Over a general field the condition on `K`-points does not
suffice, but translations by all geometric points do: `c ∈ Pic⁰(A)` exactly when `c` is invariant
under translation by every point of `A` with values in an algebraically closed field
(`TauCeti.GroupScheme.mumfordClass_eq_one_iff_forall_geometricPoint_pullback_mul_eq`).

The Néron–Severi group `AbelianVariety.NeronSeveri A` is the quotient `Pic(A) / Pic⁰(A)`, that is,
`TauCeti.GroupScheme.MumfordQuotient A.toOver`. Its API (the class map, the criterion for two
classes to agree, the injective Mumford class, pullback along homomorphisms and base change) is that
of `TauCeti.GroupScheme.MumfordQuotient`.

For a general monoid scheme the kernel of the Mumford correspondence can differ from the subgroup
of algebraically trivial classes, which is why the names `picZero` and `NeronSeveri` are reserved
for abelian varieties.

In positive dimension no ample class lies in `Pic⁰(A)`
(`AbelianVariety.dim_eq_zero_of_isAmple_of_mem_picZero`): for `c ∈ Pic⁰(A)` the class
`c · [-1]^*c` is trivial, while it is ample when `c` is, and an abelian variety with an ample
trivial class is quasi-affine and proper, hence finite over `K`. In particular the trivial class
is not ample (`AbelianVariety.not_isAmple_one`), so the zero homomorphism `φ_{𝒪_A}` is not a
polarization, and the Néron–Severi class of an ample class has infinite order
(`AbelianVariety.not_isOfFinOrder_mk_of_isAmple`). The same argument, applied to the restriction
of an ample class `c` to an abelian variety `B` mapping into the kernel `K(c)` of the Mumford map,
shows that `B` has dimension zero (`AbelianVariety.dim_eq_zero_of_isAmple_of_mem_pairingKernel`);
this is the input for the finiteness of `K(L)` for ample `L` (Mumford, §6, Application 1).

## References

* D. Mumford, *Abelian Varieties*, §8, the definition of `Pic⁰` and Theorem 1 there, and (iv)
  (`[-1]^*L ≅ L⁻¹` for `L ∈ Pic⁰`); §6, Application 1 (`K(L)` is finite for ample `L`).
* J. S. Milne, *Abelian Varieties* (2022 revision), Corollary 12.8.
* B. Conrad, *Polarizations*, the discussion of the `Pic⁰` kernel, p. 8.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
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

/-- **Mumford's definition of `Pic⁰`.** Over an algebraically closed field `K`, a class `c` on an
abelian variety `A` lies in `Pic⁰(A)` exactly when it is invariant under translation by every
`K`-point `x` of `A`: `t_x^*c = c`, where `t_x = TauCeti.MonObj.mulLeft x`. -/
theorem mem_picZero_iff_forall_pullback_mulLeft [IsAlgClosed K] (A : AbelianVariety K)
    {c : LineBundleClass A.toScheme} :
    c ∈ A.picZero ↔ ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver,
      LineBundleClass.pullback (MonObj.mulLeft x).left c = c :=
  GroupScheme.mumfordClass_eq_one_iff_forall_pullback_mulLeft

/-- The **Néron–Severi group** `Pic(A) / Pic⁰(A)` of an abelian variety `A`. -/
noncomputable abbrev NeronSeveri (A : AbelianVariety K) : Type (u + 1) :=
  GroupScheme.MumfordQuotient A.toOver

/-! ### Ample classes are not algebraically trivial -/

/-- **An ample class is not algebraically trivial in positive dimension.** An abelian variety
carrying an ample class in `Pic⁰` has dimension zero. -/
theorem dim_eq_zero_of_isAmple_of_mem_picZero {A : AbelianVariety K}
    {c : LineBundleClass A.toScheme} (ha : c.IsAmple) (hc : c ∈ A.picZero) : A.dim = 0 :=
  (isFinite_toOver_hom_iff A).mp (GroupScheme.isFinite_hom_of_isAmple_of_mem_ker_mumfordClass ha hc)

/-- The trivial line-bundle class of a positive-dimensional abelian variety is not ample. Thus
the zero homomorphism `φ_{𝒪_A}` is not a polarization. -/
theorem not_isAmple_one {A : AbelianVariety K} (hA : A.dim ≠ 0) :
    ¬ (1 : LineBundleClass A.toScheme).IsAmple :=
  fun ha ↦ hA (dim_eq_zero_of_isAmple_of_mem_picZero ha A.picZero.one_mem)

/-- **Abelian varieties inside `K(c)` for an ample class `c` are zero-dimensional.** Let
`f : B ⟶ A` be a homomorphism of abelian varieties whose underlying morphism is affine, for
instance an abelian subvariety or an isogeny. If `f` lies in the kernel `K(c)(B)` of the pairing of
an ample class `c` on `A`, that is, `t_{f(b)}^*c` agrees with `c` up to a class from the test
scheme, then `B` has dimension zero. -/
theorem dim_eq_zero_of_isAmple_of_mem_pairingKernel {A B : AbelianVariety K} (f : B ⟶ A)
    [IsAffineHom (Hom.toSchemeHom f)] {c : LineBundleClass A.toScheme} (ha : c.IsAmple)
    (hf : Hom.toOverHom f ∈ LineBundleClass.pairingKernel c B.toOver) : B.dim = 0 :=
  (isFinite_toOver_hom_iff B).mp
    (GroupScheme.isFinite_hom_of_isAmple_of_mem_pairingKernel (Hom.toOverHom f) ha hf)

/-- On a positive-dimensional abelian variety, the Néron–Severi class of an ample class has
infinite order. -/
theorem not_isOfFinOrder_mk_of_isAmple {A : AbelianVariety K} (hA : A.dim ≠ 0)
    {c : LineBundleClass A.toScheme} (ha : c.IsAmple) :
    ¬ IsOfFinOrder (GroupScheme.MumfordQuotient.mk c : A.NeronSeveri) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  rw [← map_pow, GroupScheme.MumfordQuotient.mk_eq_one_iff] at h
  exact hA (dim_eq_zero_of_isAmple_of_mem_picZero (ha.pow hn) h)

end TauCeti.AlgebraicGeometry.AbelianVariety
