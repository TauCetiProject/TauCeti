/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PoleRelation
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.LineBundle.Germ
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.Germ

/-!
# The pole monomials of a pointed integral curve

Let `L` be an invertible sheaf on a scheme `Z` with global sections `z` of `L`, `x` of `L ^ 2`
and `y` of `L ^ 3`, and let `p` be a point where `z` vanishes but `x` and `y` do not. Near `p`,
in a frame of `L`, the six weight-six monomials `z⁶, x z⁴, y z³, x² z², x y z, x³` are the
monomials of `weierstrassWeightedMonomials` in a non-unit and two units of the local ring.

* After pullback along a morphism from an integral scheme over a field `k`, the six monomials
  stay `k`-linearly independent in degree-zero cohomology, provided the pullback of `z` is not
  zero (`linearIndependent_pullback_weierstrassPoleMonomials`). When that cohomology has
  dimension six, as for `𝒪(6[0])` on a curve of genus one, they form a basis, so `y²` is a
  combination `∑ cᵢ mᵢ` with unique coefficients.
* For any relation `y² = ∑ cᵢ mᵢ` the coefficient `c₅` is a unit at `p`: modulo the maximal
  ideal every term but `c₅ x³` vanishes, while `y²` does not
  (`mem_basicOpen_of_weierstrassPoleRelation`).

## Main results

* `TauCeti.AlgebraicGeometry.linearIndependent_pullback_weierstrassPoleMonomials`
* `TauCeti.AlgebraicGeometry.mem_basicOpen_of_weierstrassPoleRelation`

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, Proposition III.3.1.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.2.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

private theorem linearIndependent_sections_of_pole_coefficients [IsIntegral X]
    (M : InvertibleSheaf X) {U : X.Opens} (e : Γ(M.obj, U)) (he : U ≤ M.obj.nonvanishingLocus e)
    (w : Fin 6 → Γ(M.obj, ⊤)) (a b d : Γ(X, U))
    (hw : ∀ i, M.obj.presheaf.map U.leTop.op (w i) = weierstrassWeightedMonomials a b d i • e)
    {p : X} (hp : p ∈ U) (ha0 : (X.presheaf.germ U p hp) a ≠ 0)
    (haM : (X.presheaf.germ U p hp) a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk p))
    (hbU : IsUnit ((X.presheaf.germ U p hp) b)) (hdU : IsUnit ((X.presheaf.germ U p hp) d)) :
    LinearIndependent k (fun i ↦ (cohomologyZeroEquiv M.obj).symm (w i)) := by
  let j := U.leTop
  let γ := (X.presheaf.germ U p hp).hom
  let θ := (X.presheaf.map j.op).hom.comp (baseRingToGlobalSections k X)
  let : Algebra k (X.presheaf.stalk p) := (γ.comp θ).toAlgebra
  have hlin := linearIndependent_weierstrassWeightedMonomials_of_isLocalRing (k := k)
    (mem_nonZeroDivisors_of_ne_zero ha0) haM hbU hdU
  rw [Fintype.linearIndependent_iff] at hlin ⊢
  intro r hr i
  let σ := cohomologyZeroBaseLinearEquiv k X M.obj
  have hσ (j : Fin 6) : σ ((cohomologyZeroEquiv M.obj).symm (w j)) = w j :=
    (cohomologyZeroBaseLinearEquiv_apply k X M.obj _).trans
      ((cohomologyZeroEquiv M.obj).apply_symm_apply _)
  have hsum := congrArg σ hr
  simp only [map_sum, σ.map_smul, base_smul_globalSections, hσ, map_zero] at hsum
  have hres := congrArg (M.obj.presheaf.map j.op) hsum
  simp only [map_sum, map_zero] at hres
  have h' : (∑ l, θ (r l) * weierstrassWeightedMonomials a b d l) = 0 := by
    apply injective_smul_of_le_nonvanishingLocus he
    dsimp only
    rw [Finset.sum_smul, zero_smul]
    exact (Finset.sum_congr rfl fun l _ ↦ by
      rw [mul_smul, ← hw l]
      exact (AlgebraicGeometry.Scheme.Modules.map_smul M.obj j (baseRingToGlobalSections k X (r l))
        (w l)).symm).trans hres
  apply hlin r _ i
  -- The `k`-algebra structure of the stalk is `γ ∘ θ`.
  simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply, map_sum,
    map_mul, map_zero, map_weierstrassWeightedMonomials] using congrArg γ h'

/-- Let `g` be a morphism from an integral `k`-scheme along which `z` pulls back to a nonzero
global section, and let `p` be a point such that `z` vanishes at `g p` and `x`, `y` do not. Then
the pulled-back six monomials are `k`-linearly independent. -/
theorem linearIndependent_pullback_weierstrassPoleMonomials {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] [IsIntegral Y] {Z : Scheme.{u}} (g : Y ⟶ Z)
    (L : InvertibleSheaf Z) (p : Y) (z : Γ(L.obj, ⊤)) (x : Γ(tensorPow L.obj 2, ⊤))
    (y : Γ(tensorPow L.obj 3, ⊤)) (hz : g.pullbackSections L.obj ⊤ z ≠ 0)
    (hpz : g p ∉ L.obj.nonvanishingLocus z) (hpx : g p ∈ (tensorPow L.obj 2).nonvanishingLocus x)
    (hpy : g p ∈ (tensorPow L.obj 3).nonvanishingLocus y) :
    LinearIndependent k (fun i ↦ g.cohomologyPullback (tensorPow L.obj 6) 0
      ((cohomologyZeroEquiv (tensorPow L.obj 6)).symm (weierstrassPoleMonomials z x y i))) := by
  obtain ⟨U, e, a, b, d, hp, _, he, hepow, ha, hb, hd⟩ :=
    exists_weierstrassPole_frame L (W := ⊤) (p := g p) trivial z x y
  let V := g ⁻¹ᵁ U
  let φ := (g.app U).hom
  have hgen (M : InvertibleSheaf Z) (t : Γ(M.obj, U)) (ht : U ≤ M.obj.nonvanishingLocus t) :
      V ≤ ((Scheme.Modules.pullback g).obj M.obj).nonvanishingLocus
        (g.pullbackSections M.obj U t) := by
    rw [g.nonvanishingLocus_pullbackSections]
    exact Set.preimage_mono ht
  have hunit (M : InvertibleSheaf Z) (s : Γ(M.obj, ⊤)) (t : Γ(M.obj, U)) (r : Γ(Z, U))
      (ht : U ≤ M.obj.nonvanishingLocus t) (hs : r • t = M.obj.presheaf.map U.leTop.op s) :
      IsUnit ((Y.presheaf.germ V p hp) (φ r)) ↔ g p ∈ M.obj.nonvanishingLocus s := by
    exact (isUnit_germ_iff_mem_nonvanishingLocus V.leTop _ (hgen M t ht)
      (g.pullbackSections_smul_eq_map M.obj ⊤ U.leTop hs) hp).trans
      (Iff.of_eq (congrArg (fun V : Y.Opens ↦ p ∈ V) (g.nonvanishingLocus_pullbackSections s)))
  let M := L.objTensorPow 6
  let w : Fin 6 → Γ(((InvertibleSheaf.pullback g).obj M).obj, ⊤) := fun i ↦
    g.pullbackSections M.obj ⊤ (weierstrassPoleMonomials z x y i)
  have hcoh (i : Fin 6) : g.cohomologyPullback M.obj 0 ((cohomologyZeroEquiv M.obj).symm
      (weierstrassPoleMonomials z x y i)) = (cohomologyZeroEquiv _).symm (w i) := by
    exact ((cohomologyZeroEquiv _).eq_symm_apply).mpr ((g.cohomologyZeroEquiv_cohomologyPullback
      M.obj ((cohomologyZeroEquiv M.obj).symm (weierstrassPoleMonomials z x y i))).trans
      (congrArg (g.pullbackSections M.obj ⊤) ((cohomologyZeroEquiv M.obj).apply_symm_apply _)))
  rw [funext hcoh]
  apply linearIndependent_sections_of_pole_coefficients ((InvertibleSheaf.pullback g).obj M)
    _ (hgen M (tensorPowSection e 6) (hepow 6 (by decide))) w (φ a) (φ b) (φ d) _ (p := p) hp
  · exact InvertibleSheaf.germ_ne_zero_of_smul_eq_map ((InvertibleSheaf.pullback g).obj L)
      V.leTop hz (g.pullbackSections_smul_eq_map L.obj ⊤ U.leTop ha) hp
  · exact fun hu ↦ hpz ((hunit L z e a he ha).mp hu)
  · exact (hunit (L.objTensorPow 2) x _ _ (hepow 2 (by decide)) hb).mpr hpx
  · exact (hunit (L.objTensorPow 3) y _ _ (hepow 3 (by decide)) hd).mpr hpy
  · intro i
    have h := g.pullbackSections_smul_eq_map M.obj ⊤ U.leTop (t := tensorPowSection e 6)
      (s := weierstrassPoleMonomials z x y i) (r := weierstrassWeightedMonomials a b d i) (by
        rw [map_weierstrassPoleMonomials, ← ha, ← hb, ← hd,
          weierstrassPoleMonomials_smul_tensorPowSection])
    apply h.symm.trans
    exact congrArg (· • g.pullbackSections M.obj U (tensorPowSection e 6))
      (map_weierstrassWeightedMonomials a b d φ i)

/-- At a zero of `z` where `y` is nonvanishing, the coefficient of `x³` in the weighted
Weierstrass relation is a unit in the local ring. -/
theorem mem_basicOpen_of_weierstrassPoleRelation {Z : Scheme.{u}} (L : InvertibleSheaf Z)
    (p : Z) (z : Γ(L.obj, ⊤)) (x : Γ(tensorPow L.obj 2, ⊤)) (y : Γ(tensorPow L.obj 3, ⊤))
    (c : Fin 6 → Γ(Z, ⊤))
    (h : mulTensorPowSections y y = ∑ i, c i • weierstrassPoleMonomials z x y i)
    (hpz : p ∉ L.obj.nonvanishingLocus z) (hpy : p ∈ (tensorPow L.obj 3).nonvanishingLocus y) :
    p ∈ Z.basicOpen (c 5) := by
  obtain ⟨U, e, a, b, d, hp, _, he, hepow, ha, hb, hd⟩ :=
    exists_weierstrassPole_frame L (W := ⊤) (p := p) trivial z x y
  let j := U.leTop
  let φ := (Z.presheaf.map j.op).hom
  have hsc : d ^ 2 = ∑ i, φ (c i) * weierstrassWeightedMonomials a b d i :=
    sq_eq_sum_weierstrassWeightedMonomials_of_frame L z x y c (RingHom.id _) h e a b d
      (hepow 6 (by decide)) ha hb hd
  let γ := (Z.presheaf.germ U p hp).hom
  let ρ := (IsLocalRing.residue (Z.presheaf.stalk p)).comp γ
  have ha0 : ρ a = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr fun hu ↦
    hpz ((isUnit_germ_iff_mem_nonvanishingLocus j z he ha hp).mp hu)
  have hdU : IsUnit (ρ d) := ((isUnit_germ_iff_mem_nonvanishingLocus j y
    (hepow 3 (by decide)) hd hp).mpr hpy).map (IsLocalRing.residue _)
  have hn : ρ (φ (c 5)) ≠ 0 := by
    intro h0
    have h' := congrArg ρ hsc
    apply hdU.ne_zero
    -- Every term of the relation but `c₅ x³` contains `ρ a = 0`, and `ρ c₅ = 0` kills that one.
    simpa only [Fin.sum_univ_six, weierstrassWeightedMonomials_zero,
      weierstrassWeightedMonomials_one, weierstrassWeightedMonomials_two,
      weierstrassWeightedMonomials_three, weierstrassWeightedMonomials_four,
      weierstrassWeightedMonomials_five, map_add, map_mul, map_pow, ha0, h0, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero,
      pow_eq_zero_iff] using h'
  have hu : IsUnit (γ (φ (c 5))) := IsLocalRing.notMem_maximalIdeal.mp
    ((IsLocalRing.residue_eq_zero_iff _).not.mp hn)
  have hp' : p ∈ Z.basicOpen (φ (c 5)) := (Z.mem_basicOpen _ p hp).mpr hu
  rw [(Z.basicOpen_res _ j.op : Z.basicOpen (φ (c 5)) = U ⊓ Z.basicOpen (c 5))] at hp'
  exact hp'.2

end TauCeti.AlgebraicGeometry
