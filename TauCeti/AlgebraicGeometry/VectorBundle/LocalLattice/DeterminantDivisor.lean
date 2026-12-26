/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.LengthIndex
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal
import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.RegularLocus
import TauCeti.RingTheory.OrderOfVanishing.Basic

/-!
# Determinant divisors of rational bundle isomorphisms

For a generic isomorphism `g : E_η ≅ F_η`, compare `Fₚ` with `g(Eₚ)` at each codimension-one
point. The signed length index gives a Weil divisor. On a Noetherian integral scheme the
divisors add under composition, and a generic automorphism gives the principal divisor of
its determinant. Hence the class depends only on the two bundles.

If `g` preserves the local lattices, the divisor is effective. In dimension at most one,
vanishing of its degree for weights positive on the support then characterizes extension
to a bundle isomorphism. No normality assumption is needed.
-/

public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open _root_.AlgebraicGeometry
variable {X : Scheme.{u}} [IsIntegral X] {E F H : FiniteLocallyFreeSheaf X}
    (g : (genericFiber X).obj E ≅ (genericFiber X).obj F)
    (h : (genericFiber X).obj F ≅ (genericFiber X).obj H)

variable (hg : ∀ p : CodimensionOnePoint X, Set.MapsTo g.hom.hom
    (E.localLattice p) (F.localLattice p))

section

variable [NoetherianSpace X]

/-- The coefficient at `p` is the index of the image of the source lattice in the target.
When the image lies in the target this is the length of the quotient on a Noetherian scheme.
The opposite inclusion gives the negative of the reverse quotient length. -/
noncomputable def determinantDivisor : SchemeWeilDivisor X :=
  Finsupp.ofSupportFinite (fun p : CodimensionOnePoint X ↦
    (F.localLattice p).lengthIndex (modifiedLattice g.symm p)) (by
      refine (E.finite_setOfPred_image_localLattice_ne F
        ((finiteProjectiveModules _).ι.mapIso g).toLinearEquiv).subset ?_
      intro p hp he
      apply hp
      have heq : modifiedLattice g.symm p = F.localLattice p := by
        rw [modifiedLattice_symm]
        apply SetLike.coe_injective
        rw [Submodule.map_coe, LinearMap.coe_restrictScalars]
        have h : ⇑((finiteProjectiveModules _).ι.mapIso g).toLinearEquiv = ⇑g.hom.hom := by
          funext v
          rw [Iso.toLinearEquiv_apply, Functor.mapIso_hom, ObjectProperty.ι_map]
        rwa [h] at he
      dsimp only
      rw [heq, Submodule.lengthIndex_self])

/-- The local index formula for the determinant divisor. -/
@[simp] theorem coeff_determinantDivisor (p : CodimensionOnePoint X) :
    WeilDivisor.coeff (determinantDivisor g) p =
      (F.localLattice p).lengthIndex (modifiedLattice g.symm p) := by
  rw [WeilDivisor.coeff_eq_apply, determinantDivisor, Finsupp.ofSupportFinite_coe]

@[simp] theorem determinantDivisor_mapIso (φ : E ≅ F) :
    determinantDivisor ((genericFiber X).mapIso φ) = 0 := by
  apply WeilDivisor.ext
  intro p
  rw [coeff_determinantDivisor, ← Functor.mapIso_symm, modifiedLattice_mapIso,
    Submodule.lengthIndex_self, WeilDivisor.coeff_zero]

@[simp] theorem determinantDivisor_refl (E : FiniteLocallyFreeSheaf X) :
    determinantDivisor (Iso.refl ((genericFiber X).obj E)) = 0 := by
  apply WeilDivisor.ext
  intro p
  simp only [coeff_determinantDivisor, Iso.refl_symm, modifiedLattice_refl,
    Submodule.lengthIndex_self, WeilDivisor.coeff_zero]

omit [NoetherianSpace X] in
private theorem modifiedLattice_symm_le (x : X)
    (hx : Set.MapsTo g.hom.hom (E.localLattice x) (F.localLattice x)) :
    modifiedLattice g.symm x ≤ F.localLattice x := by
  rw [modifiedLattice_symm, Submodule.map_le_iff_le_comap]
  intro v hv
  rw [Submodule.mem_comap, LinearMap.restrictScalars_apply]
  exact hx hv

include hg in
/-- If the generic map preserves lattices in codimension one, its divisor is effective. -/
theorem determinantDivisor_nonneg : 0 ≤ determinantDivisor g := by
  rw [WeilDivisor.nonneg_iff]
  intro p
  rw [coeff_determinantDivisor]
  exact Submodule.lengthIndex_nonneg (modifiedLattice_symm_le g p (hg p))

end

private theorem isNoetherianRing_stalkSubring [IsLocallyNoetherian X] (p : X) :
    IsNoetherianRing (X.stalkSubring p) :=
  isNoetherianRing_of_ringEquiv _ (X.stalkSubringEquiv p)

private theorem krullDimLE_stalkSubring (p : CodimensionOnePoint X) :
    Ring.KrullDimLE 1 (X.stalkSubring p) := by
  rw [Ring.krullDimLE_iff, ← ringKrullDim_eq_of_ringEquiv (X.stalkSubringEquiv p)]
  exact Ring.krullDimLE_iff.mp (krullDimLE_of_coheight_le p.property.le)

/-- An automorphism of a generic vector space changes any full lattice by the order
of its determinant at the codimension-one point. -/
theorem _root_.AlgebraicGeometry.Scheme.lengthIndex_map_right_self_eq_ord_det
    [IsLocallyNoetherian X] (p : CodimensionOnePoint X) {V : Type*}
    [AddCommGroup V] [Module X.functionField V] [Module (X.stalkSubring p) V]
    [IsScalarTower (X.stalkSubring p) X.functionField V]
    (L : Submodule (X.stalkSubring p) V) [L.IsFullLattice X.functionField]
    (e : V ≃ₗ[X.functionField] V) :
    L.lengthIndex (L.map (e.toLinearMap.restrictScalars (X.stalkSubring p))) =
      X.ord (LinearEquiv.det e : X.functionField) p := by
  have := isNoetherianRing_stalkSubring (p : X)
  have := krullDimLE_stalkSubring p
  have : Ring.KrullDimLE 1 (X.presheaf.stalk (p : X)) := krullDimLE_of_coheight_le p.property.le
  have hd := Submodule.lengthIndex_map_right_self_eq_log_ordFrac_det X.functionField
    L e.isUnit_det'.ne_zero
  have ho := TauCeti.Ring.ordFrac_map_of_ringEquiv (X.stalkSubringEquiv p)
    (RingHom.id X.functionField) (fun b ↦ (Scheme.coe_stalkSubringEquiv_apply (p : X) b).symm)
    (LinearMap.det e.toLinearMap)
  rw [RingHom.id_apply] at ho
  rw [ho] at hd
  rw [X.ord_eq_unzero_ordHom p.property (LinearEquiv.det e).ne_zero, WithZero.toAdd_unzero_eq_log,
    LinearEquiv.coe_det, Scheme.ordHom]
  exact hd

variable [IsNoetherian X]

/-- The determinant divisor of a composite is the sum of the two divisors. -/
theorem determinantDivisor_trans :
    determinantDivisor (g ≪≫ h) = determinantDivisor g + determinantDivisor h := by
  apply WeilDivisor.ext
  intro p
  have := isNoetherianRing_stalkSubring (p : X)
  have := krullDimLE_stalkSubring p
  simp only [WeilDivisor.coeff_add, coeff_determinantDivisor]
  rw [add_comm]
  have hi : Function.Injective (h.hom.hom.hom.restrictScalars (X.stalkSubring p)) :=
    Function.LeftInverse.injective (g := h.inv.hom) (Iso.hom_inv_id_apply h)
  rw [← Submodule.lengthIndex_map hi (F.localLattice p) (modifiedLattice g.symm p)]
  have he : modifiedLattice (g ≪≫ h).symm p =
      (modifiedLattice g.symm p).map (h.hom.hom.hom.restrictScalars (X.stalkSubring p)) := by
    rw [Iso.trans_symm, modifiedLattice_trans, Iso.symm_inv]
  rw [← he, ← modifiedLattice_symm]
  exact (Submodule.lengthIndex_add_lengthIndex X.functionField _ _ _).symm

@[simp] theorem determinantDivisor_symm :
    determinantDivisor g.symm = -determinantDivisor g := by
  rw [eq_neg_iff_add_eq_zero, ← determinantDivisor_trans, Iso.symm_self_id,
    determinantDivisor_refl]

/-- A rational automorphism gives the principal divisor of its determinant. -/
theorem determinantDivisor_aut (a : (genericFiber X).obj E ≅ (genericFiber X).obj E) :
    determinantDivisor a = (WeilDivisor.OrderSystem.ofScheme X).principalDivisor
      (Additive.ofMul (LinearEquiv.det
        ((finiteProjectiveModules _).ι.mapIso a).toLinearEquiv)) := by
  apply WeilDivisor.ext
  intro p
  rw [coeff_determinantDivisor, modifiedLattice_symm,
    WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
    SchemeWeilDivisor.orderAt_apply]
  simpa only [Iso.toLinearMap_toLinearEquiv, Functor.mapIso_hom, ObjectProperty.ι_map,
    toMul_ofMul] using Scheme.lengthIndex_map_right_self_eq_ord_det p (E.localLattice p)
      ((finiteProjectiveModules _).ι.mapIso a).toLinearEquiv

/-- Replacing the generic identification of two bundles changes the divisor by
a principal divisor, so its class depends only on the bundles. -/
theorem linearlyEquivalent_determinantDivisor
    (k : (genericFiber X).obj E ≅ (genericFiber X).obj F) :
    (WeilDivisor.OrderSystem.ofScheme X).LinearlyEquivalent
      (determinantDivisor g) (determinantDivisor k) := by
  rw [WeilDivisor.OrderSystem.linearlyEquivalent_iff_exists_principalDivisor]
  refine ⟨_, (determinantDivisor_aut (g ≪≫ k.symm)).symm.trans ?_⟩
  rw [determinantDivisor_trans, determinantDivisor_symm, sub_eq_add_neg]

/-- At a point where the forward map preserves the lattice, the determinant coefficient
vanishes exactly when the map identifies the two lattices. -/
theorem coeff_determinantDivisor_eq_zero_iff (p : CodimensionOnePoint X)
    (hp : Set.MapsTo g.hom.hom (E.localLattice p) (F.localLattice p)) :
    WeilDivisor.coeff (determinantDivisor g) p = 0 ↔
      (E.localLattice p).map (g.hom.hom.hom.restrictScalars (X.stalkSubring p)) =
        F.localLattice p := by
  have := isNoetherianRing_stalkSubring (p : X)
  have := krullDimLE_stalkSubring p
  rw [coeff_determinantDivisor, ← modifiedLattice_symm]
  constructor
  · intro hz
    refine (modifiedLattice_symm_le g p hp).eq_of_not_lt fun hlt ↦ ?_
    exact (Submodule.lengthIndex_pos_of_lt X.functionField
      (Submodule.IsLattice.fg X.functionField (F.localLattice p)) hlt).ne' hz
  · intro he
    rw [he, Submodule.lengthIndex_self]

include hg in
/-- A rational isomorphism carrying the source lattices into the target lattices on a
scheme of dimension at most one extends to a unique isomorphism exactly when its
determinant divisor has degree zero for weights positive on its support. -/
theorem existsUnique_genericFiber_mapIso_eq_iff_weightedDegree_eq_zero
    (hX : ∀ x : X, Order.coheight x ≤ 1) {w : CodimensionOnePoint X → ℤ}
    (hw : ∀ p ∈ (determinantDivisor g).support, 0 < w p) :
    (∃! φ : E ≅ F, (genericFiber X).mapIso φ = g) ↔
      WeilDivisor.weightedDegree w (determinantDivisor g) = 0 := by
  rw [WeilDivisor.weightedDegree_eq_zero_iff_of_pos_on_support
    (determinantDivisor_nonneg g hg) hw]
  constructor
  · rintro ⟨φ, rfl, -⟩
    exact determinantDivisor_mapIso φ
  · intro hd
    rw [existsUnique_genericFiber_mapIso_eq_iff_forall_codimensionOnePoint hX]
    intro p
    rw [← coeff_determinantDivisor_eq_zero_iff g p (hg p), hd, WeilDivisor.coeff_zero]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
