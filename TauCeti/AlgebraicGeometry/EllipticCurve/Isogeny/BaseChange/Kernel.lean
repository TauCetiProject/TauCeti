/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TrivialBaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Kernel
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Torsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Cokernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IsElliptic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny

/-!
# Kernels of isogenies under field extension

Let `f : F →+* K` be a field homomorphism. If an isogeny over `F` has as many points in its kernel
as its degree, then so does its base change, because the degree does not change. So the kernel of
the base change is the image of the original kernel. By `TauCeti.Isogeny.card_ker_eq_degree` this
applies to every separable isogeny if `F` is separably closed.

Conversely let `ψ : W₁ → W₂` be an isogeny over `K` of degree `n` whose source is defined over `F`,
and suppose that `W₁(F)` contains `n²` points of order dividing `n`. This forces `n` to be
invertible in `F`, and it holds for every such `n` if `F` is separably closed. The kernel of `ψ`
consists of `n`-torsion points, so it is defined over `F` and has `n` points.

Now let `F` be separably closed, let `n` be invertible in `F`, and let `W₂` also be defined over
`F`. The quotient of `W₁` by the corresponding subgroup of `W₁(F)` has over
`K` the kernel of `ψ`, so its `j`-invariant is that of `W₂`, and it is isomorphic to `W₂` over `F`.
Hence `ψ` has the same kernel as the base change of an isogeny over `F` of the same degree. In
particular an isogeny of degree `n` with cyclic kernel exists over `K` exactly when one exists over
`F`.

## Main results

* `TauCeti.Isogeny.ker_pointMapHom_map`: if an isogeny has as many points in its kernel as its
  degree, the kernel on points of its base change is the image of the kernel on points.
* `TauCeti.Isogeny.isAddCyclic_ker_map_iff`: the kernel of the base change of such an isogeny is
  cyclic exactly when the kernel of the isogeny is.
* `WeierstrassCurve.Affine.Point.torsionBy_le_range_mapAlongHom`: if a curve over `F` has `n²`
  points over `F` of order dividing `n`, its points over `K` of order dividing `n` come from `F`.
* `WeierstrassCurve.Affine.Point.le_range_mapAlongBaseChangeSelfHom_of_natCard_torsionBy`: hence
  the subgroups of order `n` consist of points over `F`.
* `TauCeti.Isogeny.ker_pointMapHom_le_range_mapAlongHom`,
  `TauCeti.Isogeny.card_ker_eq_degree_of_natCard_torsionBy`: if a curve over `F` has `n²` points
  over `F` of order dividing `n`, the kernel of an isogeny of degree `n` over `K` out of it consists
  of points over `F` and has `n` points.
* `TauCeti.Isogeny.exists_degree_eq_and_ker_map_eq`: for `F` separably closed, an isogeny over `K`
  of degree invertible in `F`, between curves defined over `F`, has the kernel of the base change of
  an isogeny over `F` of the same degree.
* `TauCeti.Isogeny.exists_degree_eq_and_isAddCyclic_ker_map_iff`: for `F` separably closed and `n`
  invertible in `F`, an isogeny of degree `n` with cyclic kernel exists over `K` exactly when one
  exists over `F`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4.10, III.4.12 and
  III.6.4.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine

/-- **If `W` has `n²` points over `F` of order dividing `n`, then all points over `K` of order
dividing `n` come from `F`.** Over a separably closed field `WeierstrassCurve.natCard_torsionBy`
gives the hypothesis for `n` invertible. -/
theorem WeierstrassCurve.Affine.Point.torsionBy_le_range_mapAlongHom {F K : Type*} [Field F]
    [Field K] [DecidableEq F] [DecidableEq K] (f : F →+* K) (W : WeierstrassCurve F) [W.IsElliptic]
    {n : ℤ} (hn : n ≠ 0)
    (hW : Nat.card (AddSubgroup.torsionBy W.toAffine.Point n) = n.natAbs ^ 2) :
    AddSubgroup.torsionBy (W.map f).toAffine.Point n ≤
      (mapAlongHom (W := W) f f.injective).range := by
  intro P hP
  obtain ⟨Q, hQ⟩ := (W.torsionMapAlong_bijective_of_natCard f
    (W.intCast_ne_zero_of_natCard_torsionBy_eq hn hW) hW).2 ⟨P, hP⟩
  exact ⟨Q, by simpa using congrArg Subtype.val hQ⟩

/-- **If `W` has `n²` points over `F` of order dividing `n`, then every subgroup of order `n` of the
points over `K` consists of points over `F`**, for the points of the trivial base changes. -/
theorem WeierstrassCurve.Affine.Point.le_range_mapAlongBaseChangeSelfHom_of_natCard_torsionBy
    {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K] (f : F →+* K)
    (W : WeierstrassCurve F) [W.IsElliptic] {Ψ : AddSubgroup ((W.map f)⁄K).toAffine.Point}
    [Finite Ψ]
    (hW : Nat.card (AddSubgroup.torsionBy W.toAffine.Point (Nat.card Ψ : ℤ)) = Nat.card Ψ ^ 2) :
    Ψ ≤ (mapAlongBaseChangeSelfHom f W).range := by
  intro P hP
  obtain ⟨P, rfl⟩ := (equivBaseChangeSelf (W.map f).toAffine).surjective P
  have h := AddSubgroup.le_torsionBy_natCard hP
  rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, AddEquiv.map_eq_zero_iff,
    ← AddSubgroup.torsionBy.nsmul_iff] at h
  rw [range_mapAlongBaseChangeSelfHom]
  exact AddSubgroup.mem_map_of_mem _
    (torsionBy_le_range_mapAlongHom f W (mod_cast Nat.card_pos.ne') (by simpa using hW) h)

namespace TauCeti.Isogeny

variable {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
  {W₁ W₂ : Affine F} [W₁.IsElliptic] [W₂.IsElliptic]

/-- **The kernel of an isogeny with as many points in its kernel as its degree does not grow** in a
field extension: the kernel on points of the base change is the image of the kernel on points. Over
a separably closed field `card_ker_eq_degree` gives the hypothesis for separable isogenies. -/
theorem ker_pointMapHom_map (φ : Isogeny W₁ W₂) (f : F →+* K) (hφ : Nat.card φ.ker = φ.degree) :
    (Hom.ofIsogeny (φ.map f)).pointMapHom.ker =
      (Hom.ofIsogeny φ).pointMapHom.ker.map (Point.mapAlongHom f f.injective) := by
  have := (Hom.ofIsogeny (φ.map f)).finite_ker_pointMapHom (Hom.ofIsogeny_ne_zero _)
  refine (AddSubgroup.eq_of_le_of_card_ge ?_ ?_).symm
  · rw [AddSubgroup.map_le_iff_le_comap, comap_mapAlongHom_ker_pointMapHom_ofIsogeny_map]
  · rw [AddSubgroup.card_map_of_injective (Point.mapAlongHom_injective f f.injective),
      ← card_ker_eq_card_ker_pointMapHom, ← card_ker_eq_card_ker_pointMapHom, hφ, ← degree_map φ f]
    exact card_ker_le_degree _

omit [W₂.IsElliptic] in
/-- If an isogeny has as many points in its kernel as its degree, then the kernel of its base change
is cyclic exactly when its kernel is. -/
theorem isAddCyclic_ker_map_iff (φ : Isogeny W₁ W₂) (f : F →+* K)
    (hφ : Nat.card φ.ker = φ.degree) : IsAddCyclic (φ.map f).ker ↔ IsAddCyclic φ.ker := by
  -- The quotient of `W₁` by the kernel of `φ` factors through `φ`, so `W₂` is elliptic.
  obtain ⟨χ, -, -⟩ := (existsUnique_comp_eq_iff_ker_le hφ (veluIsogeny W₁ φ.ker)).mpr
    (ker_veluIsogeny W₁ φ.ker).ge
  have : W₂.IsElliptic := χ.isElliptic
  rw [isAddCyclic_ker_iff, isAddCyclic_ker_iff, ker_pointMapHom_map φ f hφ]
  exact ((Hom.ofIsogeny φ).pointMapHom.ker.equivMapOfInjective _
    (Point.mapAlongHom_injective f f.injective)).isAddCyclic.symm

omit [W₂.IsElliptic] in
/-- If a curve over `F` has `n²` points over `F` of order dividing `n`, then the kernel on points of
an isogeny over `K` of degree `n` out of it consists of points over `F`. Over a separably closed
field `WeierstrassCurve.natCard_torsionBy` gives the hypothesis for `n` invertible. -/
theorem ker_pointMapHom_le_range_mapAlongHom (f : F →+* K) {V : Affine K} [V.IsElliptic]
    (ψ : Isogeny (W₁.map f) V)
    (hW₁ : Nat.card (AddSubgroup.torsionBy W₁.Point (ψ.degree : ℤ)) = ψ.degree ^ 2) :
    (Hom.ofIsogeny ψ).pointMapHom.ker ≤ (Point.mapAlongHom (W := W₁) f f.injective).range :=
  fun _ hP ↦ Point.torsionBy_le_range_mapAlongHom f W₁ (mod_cast ψ.degree_ne_zero) hW₁
    (AddSubgroup.torsionBy.nsmul_iff.mpr (ψ.nsmul_eq_zero_of_mem_ker_pointMapHom hP))

omit [W₂.IsElliptic] in
/-- If a curve over `F` has `n²` points over `F` of order dividing `n`, then an isogeny over `K` of
degree `n` out of it has `n` points in its kernel. Over a separably closed field
`WeierstrassCurve.natCard_torsionBy` gives the hypothesis for `n` invertible. -/
theorem card_ker_eq_degree_of_natCard_torsionBy (f : F →+* K) {V : Affine K} [V.IsElliptic]
    (ψ : Isogeny (W₁.map f) V)
    (hW₁ : Nat.card (AddSubgroup.torsionBy W₁.Point (ψ.degree : ℤ)) = ψ.degree ^ 2) :
    Nat.card ψ.ker = ψ.degree := by
  classical
  have hψ : (ψ.degree : F) ≠ 0 := mod_cast
    WeierstrassCurve.intCast_ne_zero_of_natCard_torsionBy_eq W₁ (mod_cast ψ.degree_ne_zero) hW₁
  let g := algebraMap K (AlgebraicClosure K)
  have hψK : (ψ.degree : K) ≠ 0 := by rwa [← map_natCast f, map_ne_zero]
  have := (ψ.isSeparable_dual_and_self_iff.mpr hψK).2
  have := isSeparable_map ψ g
  -- Over an algebraic closure of `K` the kernel has the right size and comes from `F`.
  -- The curve `(W₁.map f).map g` is `W₁.map (g.comp f)` by definition (`WeierstrassCurve.map_map`),
  -- so `ψ.map g` is also an isogeny out of the latter.
  have hW₁g : Nat.card (AddSubgroup.torsionBy W₁.Point ((ψ.map g).degree : ℤ)) =
      (ψ.map g).degree ^ 2 := by rwa [degree_map]
  have hle : (Hom.ofIsogeny (ψ.map g)).pointMapHom.ker ≤
      (Point.mapAlongHom (W := W₁.map f) g g.injective).range := fun P hP ↦ by
    obtain ⟨Q, hQ⟩ := ker_pointMapHom_le_range_mapAlongHom (W₁ := W₁) (g.comp f) (ψ.map g)
      hW₁g hP
    rw [Point.mapAlongHom_apply] at hQ
    refine ⟨Point.mapAlong f f.injective Q, ?_⟩
    rw [Point.mapAlongHom_apply]
    exact (Point.mapAlong_mapAlong f f.injective g g.injective Q).trans hQ
  calc Nat.card ψ.ker
      = Nat.card ((Hom.ofIsogeny (ψ.map g)).pointMapHom.ker.comap
          (Point.mapAlongHom g g.injective)) := by
        rw [card_ker_eq_card_ker_pointMapHom, comap_mapAlongHom_ker_pointMapHom_ofIsogeny_map]
    _ = Nat.card (Hom.ofIsogeny (ψ.map g)).pointMapHom.ker := by
        rw [← AddSubgroup.card_map_of_injective (Point.mapAlongHom_injective g g.injective),
          AddSubgroup.map_comap_eq_self hle]
    _ = ψ.degree := by rw [card_ker_pointMapHom_ofIsogeny, degree_map]

variable [IsSepClosed F]

omit [DecidableEq F] in
/-- **The kernel of an isogeny of invertible degree is the kernel of an isogeny over a separably
closed field**: an isogeny `ψ` over `K` between curves defined over the separably closed field `F`,
of degree invertible in `F`, has the same kernel as the base change of an isogeny over `F` between
the same curves and of the same degree. -/
theorem exists_degree_eq_and_ker_map_eq (f : F →+* K) (ψ : Isogeny (W₁.map f) (W₂.map f))
    (hψ : (ψ.degree : F) ≠ 0) :
    ∃ φ : Isogeny W₁ W₂, φ.degree = ψ.degree ∧ (φ.map f).ker = ψ.ker := by
  classical
  have hW₁ : Nat.card (AddSubgroup.torsionBy W₁.Point (ψ.degree : ℤ)) = ψ.degree ^ 2 := by
    simpa using WeierstrassCurve.natCard_torsionBy W₁ (n := ψ.degree) (mod_cast hψ)
  have hψcard := card_ker_eq_degree_of_natCard_torsionBy f ψ hW₁
  let e : W₁.Point →+ (W₁⁄F).toAffine.Point := Point.equivBaseChangeSelf W₁
  have he : Function.Injective e := (Point.equivBaseChangeSelf W₁).injective
  -- `Φ` is the group of points over `F` in the kernel of `ψ`, and `φ` is the quotient by `Φ`.
  let Φ := (Hom.ofIsogeny ψ).pointMapHom.ker.comap (Point.mapAlongHom f f.injective)
  have hΦ : Φ.map (Point.mapAlongHom f f.injective) = (Hom.ofIsogeny ψ).pointMapHom.ker :=
    AddSubgroup.map_comap_eq_self (ker_pointMapHom_le_range_mapAlongHom f ψ hW₁)
  have hcard : Nat.card (Φ.map e) = ψ.degree := by
    calc Nat.card (Φ.map e)
        = Nat.card (Φ.map (Point.mapAlongHom f f.injective)) := by
          rw [AddSubgroup.card_map_of_injective he,
            AddSubgroup.card_map_of_injective (Point.mapAlongHom_injective f f.injective)]
      _ = ψ.degree := by rw [hΦ, ← card_ker_eq_card_ker_pointMapHom, hψcard]
  have : Finite (Φ.map e) := Nat.finite_of_card_ne_zero (hcard ▸ ψ.degree_ne_zero)
  let φ := veluIsogeny W₁ (Φ.map e)
  have hφ : (Hom.ofIsogeny φ).pointMapHom.ker = Φ :=
    AddSubgroup.map_injective he <|
      (ker_eq_map_ker_pointMapHom φ).symm.trans (ker_veluIsogeny W₁ _)
  have hdeg : φ.degree = ψ.degree := (degree_veluIsogeny W₁ _).trans hcard
  have hφcard : Nat.card φ.ker = φ.degree := by rw [ker_veluIsogeny, degree_veluIsogeny]
  have hker : (φ.map f).ker = ψ.ker := by
    rw [ker_eq_map_ker_pointMapHom, ker_eq_map_ker_pointMapHom, ker_pointMapHom_map φ f hφcard,
      hφ, hΦ]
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
    exact φ.isAddCyclic_ker_map_iff f φ.card_ker_eq_degree
  constructor
  · rintro ⟨ψ, rfl, hψ⟩
    obtain ⟨φ, hφ, hker⟩ := exists_degree_eq_and_ker_map_eq f ψ hn
    exact ⟨φ, hφ, (key φ hφ).mp (hker ▸ hψ)⟩
  · rintro ⟨φ, hφ, hcyc⟩
    exact ⟨φ.map f, (degree_map φ f).trans hφ, (key φ hφ).mpr hcyc⟩

end TauCeti.Isogeny

end
