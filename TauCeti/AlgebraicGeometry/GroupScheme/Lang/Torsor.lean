/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Surjective
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsor
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Torsors over a finite field

Let `G` be a group scheme over a finite field `k` with `q` elements, `F` the `q`-power Frobenius and
`X` a pseudo-torsor under `G`: the morphism `(g, x) ↦ (g • x, x)` is an isomorphism
`G × X ≅ X × X`. A point `x` of `X` over a nonempty `k`-scheme `T` differs from its Frobenius
transform by a point `c` of `G`, `F(x) = c • x`. The point `g • x` is fixed by Frobenius exactly
when `F(g) * c = g`, and a Frobenius-fixed point comes from a rational point. So `X` has a rational
point if and only if this equation has a solution `g` over `T`
(`TauCeti.GroupScheme.nonempty_rationalPoint_iff_exists_qPowerFrobeniusOver_comp_mul_eq`).

For commutative `G` the equation says `F(g) / g = c⁻¹`, so it is solved over an algebraic closure
of `k` by the surjectivity of the Lang map `g ↦ F(g) / g`, for `G` connected and locally of finite
presentation. Hence every torsor under such a `G`, for a topology coarser than the fpqc topology,
has a rational point (`TauCeti.GroupScheme.nonempty_rationalPoint_of_isTorsor`). For `G` affine and
the fppf topology this says that there is a single class of torsors under the sheaf of points of `G`
(`TauCeti.GroupScheme.subsingleton_nonabelianH1_of_finite`).

## Main results

* `TauCeti.GroupScheme.nonempty_rationalPoint_iff_exists_qPowerFrobeniusOver_comp_mul_eq`: the
  Frobenius criterion for a pseudo-torsor under an arbitrary group scheme to have a rational point.
* `TauCeti.GroupScheme.nonempty_rationalPoint_of_isTorsor`: torsors under a connected commutative
  group scheme locally of finite presentation over a finite field have a rational point, for every
  topology coarser than the fpqc topology.
* `TauCeti.GroupScheme.subsingleton_nonabelianH1_of_finite`: for `G` affine as well, all fppf
  torsors under the sheaf of points of `G` are trivial.

## References

* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555–563.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped ModObj

universe w u

namespace TauCeti.GroupScheme

variable (k : Type u) [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (a : ℕ)
  (ha : Nat.card k = p ^ a) {G : Grp (Over (Spec (.of k)))} {X : Over (Spec (.of k))}
  [ModObj G.X X]

/-- **The Frobenius criterion for rational points of a pseudo-torsor.** Let `G` be a group scheme
over the finite field `k` and `X` a `k`-scheme with an action of `G` for which
`(g, x) ↦ (g • x, x)` is an isomorphism, for example a `G`-torsor for any topology. Let `x` be a
point of `X` over a nonempty `k`-scheme `T`, and `c` a point of `G` over `T` with `F(x) = c • x`.
Then `X` has a rational point if and only if `F(g) * c = g` for some point `g` of `G` over `T`. -/
theorem nonempty_rationalPoint_iff_exists_qPowerFrobeniusOver_comp_mul_eq
    [IsIso (ModObj.leftSMul G.X X)] {T : Over (Spec (.of k))} [Nonempty T.left] (x : T ⟶ X)
    (c : T ⟶ G.X)
    (hc : qPowerFrobeniusOver k a ha _ ≫ x = c • x) :
    Nonempty (𝟙_ (Over (Spec (.of k))) ⟶ X) ↔
      ∃ g : T ⟶ G.X, (qPowerFrobeniusOver k a ha _ ≫ g) * c = g := by
  -- The point `g • x` is fixed by Frobenius exactly when `F(g) * c = g`.
  have key (g : T ⟶ G.X) :
      qPowerFrobeniusOver k a ha _ ≫ (g • x) = ((qPowerFrobeniusOver k a ha _ ≫ g) * c) • x := by
    rw [ModObj.comp_smul, hc, mul_smul]
  constructor
  · rintro ⟨y⟩
    refine ⟨lift x (toUnit _ ≫ y) ≫ ModObj.diff G.X X, (ModObj.eq_lift_diff_iff G.X x _ _).2 ?_⟩
    rw [← key, ModObj.lift_diff_smul, ← Category.assoc, comp_toUnit]
  · rintro ⟨g, hg⟩
    -- Restrict the fixed point `g • x` to the residue field of a point of `T`.
    obtain ⟨t⟩ := ‹Nonempty T.left›
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (T.left.fromSpecResidueField t ≫ T.hom)
    let : Algebra k (T.left.residueField t) := φ.hom.toAlgebra
    let i : Over.mk (Spec.algebraMap k (T.left.residueField t)) ⟶ T :=
      Over.homMk (T.left.fromSpecResidueField t) hφ.symm
    obtain ⟨y, -⟩ := (exists_toUnit_comp_eq_iff_qPowerFrobeniusOver_comp_eq k a ha _
      (i ≫ (g • x))).2 (by rw [← comp_qPowerFrobeniusOver_assoc, key, hg])
    exact ⟨y⟩

omit [Fact p.Prime] [CharP k p] in
/-- **Lang's theorem for torsors.** Every torsor under a connected commutative group scheme `G`
locally of finite presentation over a finite field, for a topology coarser than the fpqc topology,
has a rational point. -/
theorem nonempty_rationalPoint_of_isTorsor [Finite k] [IsCommMonObj G.X]
    [LocallyOfFinitePresentation G.X.hom] [ConnectedSpace G.X.left]
    {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ Scheme.fpqcTopology)
    (h : (J.over (Spec (.of k))).IsTorsor G X) :
    Nonempty (𝟙_ (Over (Spec (.of k))) ⟶ X) := by
  obtain ⟨p, _⟩ := CharP.exists k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have : Fintype k := Fintype.ofFinite k
  obtain ⟨a, -, ha⟩ := FiniteField.card k p
  rw [← Nat.card_eq_fintype_card] at ha
  -- A geometric point `x` of `X`, and the point `c` of `G` with `F(x) = c • x`.
  let Ω := AlgebraicClosure k
  let T := Over.mk (Spec.algebraMap k Ω)
  have : Nonempty T.left := inferInstanceAs (Nonempty (Spec (.of Ω)))
  have := surjective_of_isTorsor hJ h
  have := locallyOfFinitePresentation_of_isTorsor hJ h
  obtain ⟨x₀, hx₀⟩ := (X.hom.exists_comp_eq_iff_mem_range T.hom).2 (X.hom.surjective _)
  let x : T ⟶ X := Over.homMk x₀ hx₀
  obtain ⟨c, hc, -⟩ := h.existsUnique_smul_eq x (qPowerFrobeniusOver k a ha T ≫ x)
  -- By Lang's theorem `c⁻¹ = F(g) / g` for a point `g` of `G`.
  let G' : CommGrp (Over (Spec (.of k))) := ⟨G.X⟩
  have : LocallyOfFinitePresentation G'.X.hom := ‹LocallyOfFinitePresentation G.X.hom›
  have : GeometricallyConnected G'.X.hom := geometricallyConnected_of_section (Over.w η[G.X])
  let L := (langMap k a ha G').hom.hom.hom
  have := surjective_langMap k a ha G'
  have : LocallyOfFiniteType (L.left ≫ G.X.hom) := by
    rw [Over.w L]
    infer_instance
  have := locallyOfFiniteType_of_comp L.left G.X.hom
  obtain ⟨g₀, hg₀⟩ := (L.left.exists_comp_eq_iff_mem_range (c⁻¹).left).2 (L.left.surjective _)
  let g : T ⟶ G.X := Over.homMk g₀ (by rw [← Over.w L, reassoc_of% hg₀, Over.w])
  have hg : (qPowerFrobeniusOver k a ha T ≫ g) / g = c⁻¹ :=
    (comp_langMap_hom_hom_hom k a ha (G := G') g).symm.trans (Over.OverMorphism.ext hg₀)
  have := h.isIso_leftSMul
  refine (nonempty_rationalPoint_iff_exists_qPowerFrobeniusOver_comp_mul_eq k a ha x c
    hc.symm).2 ⟨g, ?_⟩
  rw [div_eq_iff_eq_mul.1 hg, inv_mul_cancel_comm]

omit [Fact p.Prime] [CharP k p] in
/-- Over a finite field, all torsors under the sheaf of points of a connected commutative affine
group scheme `G` locally of finite presentation are trivial: `H¹(k, G) = 1` for the fppf
topology. -/
theorem subsingleton_nonabelianH1_of_finite [Finite k] [IsCommMonObj G.X] [IsAffineHom G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] [ConnectedSpace G.X.left] :
    Subsingleton (Sheaf.NonabelianH1
      ((Scheme.fppfTopology.over (Spec (.of k))).uliftYonedaGrp.{w}.obj G)) :=
  subsingleton_nonabelianH1_iff.2 fun _ _ h ↦
    let ⟨x⟩ := nonempty_rationalPoint_of_isTorsor k Scheme.fppfTopology_le_fpqcTopology h
    ⟨x.left, Over.w x⟩

end TauCeti.GroupScheme
