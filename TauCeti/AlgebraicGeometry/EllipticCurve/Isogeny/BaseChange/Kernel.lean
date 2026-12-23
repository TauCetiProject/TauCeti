/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Torsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Cokernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny

/-!
# Kernels of isogenies under extension of a separably closed field

Let `f : F →+* K` be a field homomorphism with `F` separably closed. A separable isogeny over `F`
has as many points in its kernel as its degree, and the degree does not change under base change.
So the kernel of the base change is the image of the original kernel.

Conversely let `ψ : W₁ → W₂` be an isogeny over `K` between curves defined over `F`, of degree `n`
invertible in `F`. Its kernel consists of `n`-torsion points, and these are defined over `F`. The
quotient of `W₁` by the corresponding subgroup of `W₁(F)` has over `K` the kernel of `ψ`, so its
`j`-invariant is that of `W₂`, and it is isomorphic to `W₂` over `F`. Hence `ψ` has the same kernel
as the base change of an isogeny over `F` of the same degree. In particular an isogeny of degree `n`
with cyclic kernel exists over `K` exactly when one exists over `F`.

## Main results

* `TauCeti.Isogeny.Hom.comap_mapAlongHom_ker_pointMapHom_map`: a point over `F` is in the kernel of
  a base change exactly when it is in the kernel, for any field `F`.
* `TauCeti.Isogeny.ker_pointMapHom_map`: the kernel on points of the base change of a separable
  isogeny is the image of the kernel on points.
* `TauCeti.Isogeny.ker_pointMapHom_le_range_mapAlongHom`,
  `TauCeti.Isogeny.card_ker_eq_degree_of_natCast_degree_ne_zero`: the kernel of an isogeny over
  `K` out of a curve defined over `F`, of degree invertible in `F`, consists of points over `F` and
  has as many points as the degree.
* `TauCeti.Isogeny.exists_degree_eq_and_ker_map_eq`: an isogeny over `K` of degree invertible in
  `F`, between curves defined over `F`, has the kernel of the base change of an isogeny over `F` of
  the same degree.
* `TauCeti.Isogeny.exists_degree_eq_and_isAddCyclic_ker_map_iff`: an isogeny of degree `n` with
  cyclic kernel exists over `K` exactly when one exists over `F`, for `n` invertible in `F`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4.10, III.4.12 and
  III.6.4.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauCeti.Isogeny

variable {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
  [IsSepClosed F] {W₁ W₂ : Affine F} [W₁.IsElliptic] [W₂.IsElliptic]

omit [IsSepClosed F] in
/-- A point over `F` is in the kernel of the base change of a morphism exactly when it is in the
kernel of the morphism. -/
theorem Hom.comap_mapAlongHom_ker_pointMapHom_map (h : Hom W₁ W₂) (f : F →+* K) :
    (h.map f).pointMapHom.ker.comap (Point.mapAlongHom f f.injective) = h.pointMapHom.ker := by
  ext P
  rw [AddSubgroup.mem_comap, Hom.mem_ker_pointMapHom_iff, Hom.mem_ker_pointMapHom_iff,
    Point.mapAlongHom_apply, Hom.pointMap_map, ← Point.mapAlong_zero f f.injective,
    (Point.mapAlong_injective f f.injective).eq_iff]

private theorem ker_pointMapHom_map_of_isSepClosed [IsSepClosed K] (φ : Isogeny W₁ W₂)
    (f : F →+* K) [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField] :
    (Hom.ofIsogeny (φ.map f)).pointMapHom.ker =
      (Hom.ofIsogeny φ).pointMapHom.ker.map (Point.mapAlongHom f f.injective) := by
  have := isSeparable_map φ f
  have := (Hom.ofIsogeny (φ.map f)).finite_ker_pointMapHom (Hom.ofIsogeny_ne_zero _)
  refine (AddSubgroup.eq_of_le_of_card_ge ?_ ?_).symm
  · rw [AddSubgroup.map_le_iff_le_comap, ← Hom.ofIsogeny_map,
      Hom.comap_mapAlongHom_ker_pointMapHom_map]
  · rw [AddSubgroup.card_map_of_injective (Point.mapAlongHom_injective f f.injective),
      card_ker_pointMapHom_ofIsogeny, card_ker_pointMapHom_ofIsogeny, degree_map]

/-- **The kernel of a separable isogeny over a separably closed field `F` does not grow** in an
extension `K` of `F`: the kernel on points of the base change is the image of the kernel on
points. -/
theorem ker_pointMapHom_map (φ : Isogeny W₁ W₂) (f : F →+* K)
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField] :
    (Hom.ofIsogeny (φ.map f)).pointMapHom.ker =
      (Hom.ofIsogeny φ).pointMapHom.ker.map (Point.mapAlongHom f f.injective) := by
  classical
  rw [← Hom.comap_mapAlongHom_ker_pointMapHom_map (Hom.ofIsogeny φ) f, Hom.ofIsogeny_map,
    AddSubgroup.map_comap_eq_self]
  intro P hP
  -- Over an algebraic closure of `K` the kernel comes from `F`, by counting.
  let g := algebraMap K (AlgebraicClosure K)
  rw [← Hom.comap_mapAlongHom_ker_pointMapHom_map _ g, AddSubgroup.mem_comap,
    Hom.ofIsogeny_map] at hP
  -- The curve `(W₁.map f).map g` is `W₁.map (g.comp f)` by definition (`WeierstrassCurve.map_map`),
  -- so points of the two are compared by `exact` and not by rewriting.
  have h := ker_pointMapHom_map_of_isSepClosed φ (g.comp f)
  rw [← map_map φ f g] at h
  obtain ⟨Q, -, hQ⟩ := h.le hP
  rw [Point.mapAlongHom_apply, Point.mapAlongHom_apply] at hQ
  refine ⟨Q, Point.mapAlong_injective g g.injective ?_⟩
  rw [Point.mapAlongHom_apply]
  exact (Point.mapAlong_mapAlong f f.injective g g.injective Q).trans hQ

omit [W₂.IsElliptic] in
/-- The kernel on points of an isogeny over `K` out of a curve defined over the separably closed
field `F` consists of points over `F`, if the degree is invertible. -/
theorem ker_pointMapHom_le_range_mapAlongHom (f : F →+* K) {V : Affine K} [V.IsElliptic]
    (ψ : Isogeny (W₁.map f) V) (hψ : (ψ.degree : F) ≠ 0) :
    (Hom.ofIsogeny ψ).pointMapHom.ker ≤ (Point.mapAlongHom (W := W₁) f f.injective).range := by
  intro P hP
  obtain ⟨Q, hQ⟩ := (WeierstrassCurve.torsionMapAlong_bijective W₁ f (N := ψ.degree)
    (mod_cast hψ)).2 ⟨P, (Submodule.mem_torsionBy_iff _ _).mpr (by
      rw [natCast_zsmul, ψ.nsmul_eq_zero_of_mem_ker_pointMapHom hP])⟩
  exact ⟨Q, by simpa using congrArg Subtype.val hQ⟩

omit [DecidableEq F] [W₂.IsElliptic] in
/-- An isogeny over `K` of invertible degree, out of a curve defined over the separably closed field
`F`, has as many points in its kernel as its degree. -/
theorem card_ker_eq_degree_of_natCast_degree_ne_zero (f : F →+* K) {V : Affine K} [V.IsElliptic]
    (ψ : Isogeny (W₁.map f) V) (hψ : (ψ.degree : F) ≠ 0) : Nat.card ψ.ker = ψ.degree := by
  classical
  let g := algebraMap K (AlgebraicClosure K)
  have hψK : (ψ.degree : K) ≠ 0 := by rwa [← map_natCast f, map_ne_zero]
  have := (ψ.isSeparable_dual_and_self_iff.mpr hψK).2
  have := isSeparable_map ψ g
  -- Over an algebraic closure of `K` the kernel has the right size and comes from `F`.
  -- The curve `(W₁.map f).map g` is `W₁.map (g.comp f)` by definition (`WeierstrassCurve.map_map`),
  -- so `ψ.map g` is also an isogeny out of the latter.
  have hdeg : ((ψ.map g).degree : F) ≠ 0 := by rwa [degree_map]
  have hle : (Hom.ofIsogeny (ψ.map g)).pointMapHom.ker ≤
      (Point.mapAlongHom (W := W₁.map f) g g.injective).range := fun P hP ↦ by
    obtain ⟨Q, hQ⟩ := ker_pointMapHom_le_range_mapAlongHom (W₁ := W₁) (g.comp f) (ψ.map g)
      hdeg hP
    rw [Point.mapAlongHom_apply] at hQ
    refine ⟨Point.mapAlong f f.injective Q, ?_⟩
    rw [Point.mapAlongHom_apply]
    exact (Point.mapAlong_mapAlong f f.injective g g.injective Q).trans hQ
  rw [ker_eq_map_ker_pointMapHom, AddSubgroup.card_map_of_injective
      (Point.equivBaseChangeSelf _).injective, ← Hom.comap_mapAlongHom_ker_pointMapHom_map _ g,
    Hom.ofIsogeny_map,
    ← AddSubgroup.card_map_of_injective (Point.mapAlongHom_injective g g.injective),
    AddSubgroup.map_comap_eq_self hle, card_ker_pointMapHom_ofIsogeny, degree_map]

omit [DecidableEq F] in
/-- **Isogenies of invertible degree are defined over a separably closed field, up to an
isomorphism of the target**: an isogeny `ψ` over `K` between curves defined over the separably
closed field `F`, of degree invertible in `F`, has the same kernel as the base change of an isogeny
over `F` of the same degree. -/
theorem exists_degree_eq_and_ker_map_eq (f : F →+* K) (ψ : Isogeny (W₁.map f) (W₂.map f))
    (hψ : (ψ.degree : F) ≠ 0) :
    ∃ φ : Isogeny W₁ W₂, φ.degree = ψ.degree ∧ (φ.map f).ker = ψ.ker := by
  classical
  have hψcard := card_ker_eq_degree_of_natCast_degree_ne_zero f ψ hψ
  let e : W₁.Point →+ (W₁⁄F).toAffine.Point := Point.equivBaseChangeSelf W₁
  have he : Function.Injective e := (Point.equivBaseChangeSelf W₁).injective
  -- `Φ` is the group of points over `F` in the kernel of `ψ`, and `φ` is the quotient by `Φ`.
  let Φ := (Hom.ofIsogeny ψ).pointMapHom.ker.comap (Point.mapAlongHom f f.injective)
  have hΦ : Φ.map (Point.mapAlongHom f f.injective) = (Hom.ofIsogeny ψ).pointMapHom.ker :=
    AddSubgroup.map_comap_eq_self (ker_pointMapHom_le_range_mapAlongHom f ψ hψ)
  have hcard : Nat.card (Φ.map e) = ψ.degree := by
    rw [AddSubgroup.card_map_of_injective he, ← hψcard, ker_eq_map_ker_pointMapHom ψ, ← hΦ,
      AddSubgroup.card_map_of_injective (Point.equivBaseChangeSelf _).injective,
      AddSubgroup.card_map_of_injective (Point.mapAlongHom_injective f f.injective)]
  have : Finite (Φ.map e) := Nat.finite_of_card_ne_zero (hcard ▸ ψ.degree_ne_zero)
  let φ := veluIsogeny W₁ (Φ.map e)
  have hφ : (Hom.ofIsogeny φ).pointMapHom.ker = Φ :=
    AddSubgroup.map_injective he <|
      (ker_eq_map_ker_pointMapHom φ).symm.trans (ker_veluIsogeny W₁ _)
  have hdeg : φ.degree = ψ.degree := (degree_veluIsogeny W₁ _).trans hcard
  have hker : (φ.map f).ker = ψ.ker := by
    rw [ker_eq_map_ker_pointMapHom, ker_eq_map_ker_pointMapHom, ker_pointMapHom_map, hφ, hΦ]
  -- The quotient has the `j`-invariant of `W₂` over `K`, hence over `F`, so it is isomorphic to it.
  have hj := j_eq_of_ker_eq (by rw [hker, hψcard, degree_map, hdeg]) hψcard hker
  rw [WeierstrassCurve.map_j, WeierstrassCurve.map_j, f.injective.eq_iff] at hj
  obtain ⟨χ, hχ⟩ := exists_degree_eq_one_iff_j_eq.mpr hj
  refine ⟨χ.comp φ, by rw [degree_comp, hχ, hdeg, one_mul], ?_⟩
  rw [comp_map, ker_comp_of_degree_eq_one (by rw [degree_map, hχ]), hker]

/-- **The existence of a cyclic isogeny of degree `n` does not change in an extension of a separably
closed field**, for `n` invertible: there is an isogeny of degree `n` with cyclic kernel between the
base changes of `W₁` and `W₂` to `K` exactly when there is one over `F`. -/
theorem exists_degree_eq_and_isAddCyclic_ker_map_iff (f : F →+* K) {n : ℕ} (hn : (n : F) ≠ 0) :
    (∃ ψ : Isogeny (W₁.map f) (W₂.map f), ψ.degree = n ∧ IsAddCyclic ψ.ker) ↔
      ∃ φ : Isogeny W₁ W₂, φ.degree = n ∧ IsAddCyclic φ.ker := by
  have key (φ : Isogeny W₁ W₂) (hφ : φ.degree = n) :
      IsAddCyclic (φ.map f).ker ↔ IsAddCyclic φ.ker := by
    have := (φ.isSeparable_dual_and_self_iff.mpr (hφ ▸ hn)).2
    rw [isAddCyclic_ker_iff, isAddCyclic_ker_iff, ker_pointMapHom_map]
    exact ((Hom.ofIsogeny φ).pointMapHom.ker.equivMapOfInjective _
      (Point.mapAlongHom_injective f f.injective)).isAddCyclic.symm
  constructor
  · rintro ⟨ψ, rfl, hψ⟩
    obtain ⟨φ, hφ, hker⟩ := exists_degree_eq_and_ker_map_eq f ψ hn
    exact ⟨φ, hφ, (key φ hφ).mp (hker ▸ hψ)⟩
  · rintro ⟨φ, hφ, hcyc⟩
    exact ⟨φ.map f, (degree_map φ f).trans hφ, (key φ hφ).mpr hcyc⟩

end TauCeti.Isogeny

end
