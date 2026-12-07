/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PoleRelation
public import TauCeti.AlgebraicGeometry.Curves.Genus.One.SectionPowers
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.LineBundle.Germ

/-!
# The pole monomials of a pointed integral curve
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
  have hlin := linearIndependent_weierstrassWeightedMonomials_of_localRing (k := k)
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
  have hlast := congrArg γ h'
  simp only [Algebra.smul_def]
  change ∑ l, γ (θ (r l)) * weierstrassWeightedMonomials (γ a) (γ b) (γ d) l = 0
  simpa only [map_sum, map_mul, map_zero,
    show ∀ l, γ (weierstrassWeightedMonomials a b d l) =
        weierstrassWeightedMonomials (γ a) (γ b) (γ d) l from fun l ↦ by
          fin_cases l <;> simp [weierstrassWeightedMonomials]] using hlast

private theorem unit_germ_of_frame_iff {U : X.Opens} {p : X} (hp : p ∈ U)
    (M : InvertibleSheaf X) (s : Γ(M.obj, ⊤)) (t : Γ(M.obj, U)) (r : Γ(X, U))
    (ht : U ≤ M.obj.nonvanishingLocus t) (hs : r • t = M.obj.presheaf.map U.leTop.op s) :
    IsUnit ((X.presheaf.germ U p hp) r) ↔ p ∈ M.obj.nonvanishingLocus s := by
  rw [← X.mem_basicOpen r p hp, basicOpen_eq_inf_nonvanishingLocus U.leTop s ht hs]
  exact and_iff_right hp

private theorem nonzero_germ_of_frame [IsIntegral X] {U : X.Opens} {p : X} (hp : p ∈ U)
    (M : InvertibleSheaf X) (s : Γ(M.obj, ⊤)) (t : Γ(M.obj, U)) (a : Γ(X, U))
    (hs : a • t = M.obj.presheaf.map U.leTop.op s) (hs0 : s ≠ 0) :
    (X.presheaf.germ U p hp) a ≠ 0 := by
  have : Nonempty U := ⟨⟨p, hp⟩⟩
  intro h
  have ha : a = 0 := (germ_injective_of_isIntegral X p hp) (h.trans (map_zero _).symm)
  exact hs0 (M.map_injective_of_isIntegral U.leTop (by rw [← hs, ha, zero_smul, map_zero]))

/-- The reductions of the six pole monomials are independent on an integral fibre if
`z` reduces to a nonzero section vanishing at the marked point, and `x,y` do not vanish there. -/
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
  have hbse (M : InvertibleSheaf Z) (s : Γ(M.obj, ⊤)) (t : Γ(M.obj, U)) {r : Γ(Z, U)}
      (h : r • t = M.obj.presheaf.map U.leTop.op s) :
      φ r • g.pullbackSections M.obj U t = ((Scheme.Modules.pullback g).obj M.obj).presheaf.map
        V.leTop.op (g.pullbackSections M.obj ⊤ s) := by
    exact ((g.pullbackSections M.obj U).map_smulₛₗ r t).symm.trans
      ((congrArg (g.pullbackSections M.obj U) h).trans
        (g.pullbackSections_restrict M.obj ⊤ U.leTop s).symm)
  have hgen (M : InvertibleSheaf Z) (t : Γ(M.obj, U)) (ht : U ≤ M.obj.nonvanishingLocus t) :
      V ≤ ((Scheme.Modules.pullback g).obj M.obj).nonvanishingLocus
        (g.pullbackSections M.obj U t) := by
    rw [g.nonvanishingLocus_pullbackSections]
    exact Set.preimage_mono ht
  have hunit (M : InvertibleSheaf Z) (s : Γ(M.obj, ⊤)) (t : Γ(M.obj, U)) (r : Γ(Z, U))
      (ht : U ≤ M.obj.nonvanishingLocus t) (hs : r • t = M.obj.presheaf.map U.leTop.op s) :
      IsUnit ((Y.presheaf.germ V p hp) (φ r)) ↔ g p ∈ M.obj.nonvanishingLocus s := by
    exact (unit_germ_of_frame_iff (X := Y) (U := V) (p := p) hp ((InvertibleSheaf.pullback g).obj M)
        _ _ _ (hgen M t ht) (hbse M s t hs)).trans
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
  · exact nonzero_germ_of_frame (U := V) (p := p) hp ((InvertibleSheaf.pullback g).obj L)
      _ _ _ (hbse L z e ha) hz
  · exact fun hu ↦ hpz ((hunit L z e a he ha).mp hu)
  · exact (hunit (L.objTensorPow 2) x _ _ (hepow 2 (by decide)) hb).mpr hpx
  · exact (hunit (L.objTensorPow 3) y _ _ (hepow 3 (by decide)) hd).mpr hpy
  · intro i
    have h := hbse M (weierstrassPoleMonomials z x y i) (tensorPowSection e 6)
      (r := weierstrassWeightedMonomials a b d i) (by
        rw [map_weierstrassPoleMonomials, ← ha, ← hb, ← hd,
          weierstrassPoleMonomials_smul_tensorPowSection])
    apply h.symm.trans
    exact congrArg (· • g.pullbackSections M.obj U (tensorPowSection e 6))
      (show φ (weierstrassWeightedMonomials a b d i) =
        weierstrassWeightedMonomials (φ a) (φ b) (φ d) i by
        fin_cases i <;> simp [weierstrassWeightedMonomials])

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
    hpz ((unit_germ_of_frame_iff hp L z e a he ha).mp hu)
  have hdU : IsUnit (ρ d) := ((unit_germ_of_frame_iff hp (L.objTensorPow 3) y _ _
    (hepow 3 (by decide)) hd).mpr hpy).map (IsLocalRing.residue _)
  have hn : ρ (φ (c 5)) ≠ 0 := by
    intro h0
    have h' := congrArg ρ hsc
    apply hdU.ne_zero
    simpa [weierstrassWeightedMonomials, Fin.sum_univ_succ, ha0, h0] using h'
  have hu : IsUnit (γ (φ (c 5))) := IsLocalRing.notMem_maximalIdeal.mp
    ((IsLocalRing.residue_eq_zero_iff _).not.mp hn)
  have hp' : p ∈ Z.basicOpen (φ (c 5)) := (Z.mem_basicOpen _ p hp).mpr hu
  rw [show Z.basicOpen (φ (c 5)) = U ⊓ Z.basicOpen (c 5) from Z.basicOpen_res _ j.op] at hp'
  exact hp'.2

end TauCeti.AlgebraicGeometry
